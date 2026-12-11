#!/bin/sh
# Regenerates the TLS test fixtures (keys for tests only; never use them
# for anything else). Run from anywhere; writes into this directory.
#
#   ca.pem                 test CA (its key is thrown away)
#   server.pem, server.key localhost and 127.0.0.1, signed by the test CA
#   other.pem, other.key   other.test only, signed by the test CA (hostname mismatch)
#   rogue_ca.pem           an unrelated CA (untrusted server)
#
# P-256 keys, valid for 100 years.
set -e
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
days=36500
ec="-newkey ec -pkeyopt ec_paramgen_curve:P-256 -nodes"
openssl req -x509 $ec -keyout "$tmp/ca.key" -out ca.pem -days $days \
  -subj "/CN=Tygin test CA" -addext "basicConstraints=critical,CA:TRUE" \
  -addext "keyUsage=critical,keyCertSign,cRLSign"
openssl req -x509 $ec -keyout "$tmp/rogue.key" -out rogue_ca.pem -days $days \
  -subj "/CN=Tygin rogue CA" -addext "basicConstraints=critical,CA:TRUE" \
  -addext "keyUsage=critical,keyCertSign,cRLSign"
leaf() { # name, CN, subjectAltName
  openssl req -new $ec -keyout "$1.key" -out "$tmp/$1.csr" -subj "/CN=$2"
  printf 'basicConstraints=CA:FALSE\nkeyUsage=critical,digitalSignature\nextendedKeyUsage=serverAuth\nsubjectAltName=%s\n' "$3" > "$tmp/$1.ext"
  openssl x509 -req -in "$tmp/$1.csr" -CA ca.pem -CAkey "$tmp/ca.key" -CAcreateserial \
    -out "$1.pem" -days $days -extfile "$tmp/$1.ext"
}
leaf server localhost "DNS:localhost,IP:127.0.0.1"
leaf other other.test "DNS:other.test"
rm -f ca.srl
