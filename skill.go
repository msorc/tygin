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

// Skill is the content of SkillDir.
func Skill() fs.FS {
	sub, err := fs.Sub(skill, SkillDir)
	if err != nil {
		panic(err) // SkillDir is a valid path
	}
	return sub
}
