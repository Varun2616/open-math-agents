import OMAStatements.S_mo_286370
import Mathlib

open OMA.S_mo_286370

theorem OMA.solution : type_of% @OMA.S_mo_286370.main := by
  intro p h1 h2
  set q := p * (1 - p)
  have hq : 0 < q := by nlinarith
  have ht : 0 < p - 1 / 2 := by linarith
  have h4 : 0 < 1 - 4 * q := by nlinarith
  have g {a b c : ℝ} (h : b - a = c) (hc : 0 < c) : a < b := by linarith
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [P, W]
  · exact g (show _ = (p - 1 / 2) * (16 * q ^ 4) by ring) (by positivity)
  · exact g (show _ = (p - 1 / 2) * (q ^ 6 * (384 + 192 * q)) by ring) (by positivity)
  · exact g (show _ = (p - 1 / 2) * (q ^ 6 * (324 + 432 * q)) by ring) (by positivity)
  · ring
  · ring
  · exact g (show _ = (p - 1 / 2) * (60 * q ^ 6 * (1 - 4 * q)) by ring) (by positivity)
  · exact g (show _ = (p - 1 / 2) * (1680 * q ^ 8 * (1 - 4 * q) * (1 + 2 * q)) by ring) (by positivity)
