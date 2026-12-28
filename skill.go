// Package tygin embeds what the compiler ships from the top of the
// repository, which a package in a subdirectory cannot reach.
package tygin

import (
	"embed"
	"io/fs"
)

// SkillDir is where the skill for writing Tygin lives, here and in a
// project that 'tygin init' made.
const SkillDir = ".claude/skills/tygin"

//go:embed .claude/skills/tygin
var skill embed.FS

//go:embed apps/stockroom/*.tgn
var service embed.FS

// Skill is the content of SkillDir.
func Skill() fs.FS { return dirOf(skill, SkillDir) }

// Service is the .tgn files of apps/stockroom, which 'tygin init -service'
// writes.
func Service() fs.FS { return dirOf(service, "apps/stockroom") }

func dirOf(f fs.FS, dir string) fs.FS {
	sub, err := fs.Sub(f, dir)
	if err != nil {
		panic(err) // dir is a valid path
	}
	return sub
}
