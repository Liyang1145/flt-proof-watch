import unittest
from audit import scan, audit
from pathlib import Path
import subprocess
import tempfile


class AuditTest(unittest.TestCase):
    def test_comments_strings_and_real_placeholder(self):
        src = '''/-! -- a block comment
/- nested sorry -/
-- " -/
theorem sample : True := by
  let label := "sorry"
  -- admit
  sorry
'''
        self.assertEqual(scan(src), [{"line": 7, "near_declaration": "sample"}])

    def test_unterminated_comment_does_not_look_clean(self):
        with self.assertRaises(ValueError):
            scan("/- unfinished")

    def test_looks_at_commit_not_modified_worktree(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp)
            def git(*args):
                subprocess.run(("git", "-C", tmp, *args), check=True, capture_output=True)
            git("init", "-q")
            (p / "FLT").mkdir()
            src = p / "FLT" / "Proof.lean"
            src.write_text("\ntheorem fixture : True := by sorry\n")
            git("add", ".")
            git("-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                "commit", "-qm", "fixture")
            src.write_text("theorem fixture : True := by trivial\n")
            self.assertEqual(audit(p)["findings"][0]["line"], 2)
