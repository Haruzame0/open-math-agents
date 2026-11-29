import OMAReductions.R_oeis_a057905_R1
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum

namespace OMA.R_oeis_a057905_R1_H1_R1

private theorem cube9 (x : ℕ) : x ^ 3 % 9 = 0 ∨ x ^ 3 % 9 = 1 ∨ x ^ 3 % 9 = 8 := by
  have table : ∀ r : Fin 9, r.val ^ 3 % 9 = 0 ∨ r.val ^ 3 % 9 = 1 ∨ r.val ^ 3 % 9 = 8 := by decide
  rw [Nat.pow_mod]
  exact table ⟨x % 9, Nat.mod_lt _ (by decide)⟩

private theorem cube7 (x : ℕ) : x ^ 3 % 7 = 0 ∨ x ^ 3 % 7 = 1 ∨ x ^ 3 % 7 = 6 := by
  have table : ∀ r : Fin 7, r.val ^ 3 % 7 = 0 ∨ r.val ^ 3 % 7 = 1 ∨ r.val ^ 3 % 7 = 6 := by decide
  rw [Nat.pow_mod]
  exact table ⟨x % 7, Nat.mod_lt _ (by decide)⟩

private theorem root3 (x : ℕ) (h : x ^ 3 % 9 = 8) : x % 3 = 2 := by
  have table : ∀ r : Fin 9, r.val ^ 3 % 9 = 8 → r.val % 3 = 2 := by decide
  rw [Nat.pow_mod] at h
  rw [← Nat.mod_mod_of_dvd x (by decide : 3 ∣ 9)]
  exact table ⟨x % 9, Nat.mod_lt _ (by decide)⟩ h

private theorem root21 (x : ℕ) (h : x % 3 = 2) :
    (x ^ 3 % 7 = 0 → x % 21 = 14) ∧
    (x ^ 3 % 7 = 1 → x % 21 ∈ ([2, 8, 11] : List ℕ)) ∧
    (x ^ 3 % 7 = 6 → x % 21 ∈ ([5, 17, 20] : List ℕ)) := by
  have tab : ∀ r : Fin 21, r.val % 3 = 2 →
      (r.val ^ 3 % 7 = 0 → r.val = 14) ∧
      (r.val ^ 3 % 7 = 1 → r.val ∈ ([2, 8, 11] : List ℕ)) ∧
      (r.val ^ 3 % 7 = 6 → r.val ∈ ([5, 17, 20] : List ℕ)) := by decide
  rw [← Nat.mod_mod_of_dvd x (by decide : 3 ∣ 21)] at h
  have he : (x % 21) ^ 3 % 7 = x ^ 3 % 7 := by
    rw [Nat.pow_mod (x % 21), Nat.mod_mod_of_dvd x (by decide : 7 ∣ 21), ← Nat.pow_mod]
  simpa only [he] using tab ⟨x % 21, Nat.mod_lt _ (by decide)⟩ h

private theorem cube_bound (x : ℕ) (h : x ^ 3 ≤ 7373170279850) : x ≤ 19463 := by
  by_contra! hbig
  have he := Nat.pow_le_pow_left (show 19464 ≤ x by omega) 3
  norm_num at he
  omega

private theorem sum_residues (a b c d m : ℕ) :
    (a + b + c + d) % m = (a % m + b % m + c % m + d % m) % m := by
  exact (((Nat.mod_modEq a m).add (Nat.mod_modEq b m)).add (Nat.mod_modEq c m)).add
    (Nat.mod_modEq d m) |>.symm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem patterns9 (a b c d : Fin 9)
    (ha : a.val = 0 ∨ a.val = 1 ∨ a.val = 8) (hb : b.val = 0 ∨ b.val = 1 ∨ b.val = 8)
    (hc : c.val = 0 ∨ c.val = 1 ∨ c.val = 8) (hd : d.val = 0 ∨ d.val = 1 ∨ d.val = 8)
    (hs : (a.val + b.val + c.val + d.val) % 9 = 5) :
    a.val = 8 ∧ b.val = 8 ∧ c.val = 8 ∧ d.val = 8 := by
  have tab : ∀ a b c d : Fin 9,
    (a.val = 0 ∨ a.val = 1 ∨ a.val = 8) → (b.val = 0 ∨ b.val = 1 ∨ b.val = 8) →
    (c.val = 0 ∨ c.val = 1 ∨ c.val = 8) → (d.val = 0 ∨ d.val = 1 ∨ d.val = 8) →
    (a.val + b.val + c.val + d.val) % 9 = 5 →
    a.val = 8 ∧ b.val = 8 ∧ c.val = 8 ∧ d.val = 8 := by decide +kernel
  exact tab a b c d ha hb hc hd hs

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem patterns7 : ∀ a b c d : Fin 7,
    (a.val = 0 ∨ a.val = 1 ∨ a.val = 6) → (b.val = 0 ∨ b.val = 1 ∨ b.val = 6) →
    (c.val = 0 ∨ c.val = 1 ∨ c.val = 6) → (d.val = 0 ∨ d.val = 1 ∨ d.val = 6) →
    (a.val + b.val + c.val + d.val) % 7 = 4 →
    (a.val = 1 ∧ b.val = 1 ∧ c.val = 1 ∧ d.val = 1) ∨
    (a.val = 0 ∧ b.val = 6 ∧ c.val = 6 ∧ d.val = 6) ∨
    (a.val = 6 ∧ b.val = 0 ∧ c.val = 6 ∧ d.val = 6) ∨
    (a.val = 6 ∧ b.val = 6 ∧ c.val = 0 ∧ d.val = 6) ∨
    (a.val = 6 ∧ b.val = 6 ∧ c.val = 6 ∧ d.val = 0) := by decide +kernel

/-- All four cube bases lie in the positive residue classes modulo seven, and are two modulo three. -/
def H1 : Prop := ∀ a b c d : ℕ, a ≤ 19463 → b ≤ 19463 → c ≤ 19463 → d ≤ 19463 →
  a % 21 ∈ ([2, 8, 11] : List ℕ) → b % 21 ∈ ([2, 8, 11] : List ℕ) →
  c % 21 ∈ ([2, 8, 11] : List ℕ) → d % 21 ∈ ([2, 8, 11] : List ℕ) →
  a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 ≠ 7373170279850

/-- Three cube bases lie in the negative residue classes modulo seven and one is divisible by seven. -/
def H2 : Prop := ∀ a b c d : ℕ, a ≤ 19463 → b ≤ 19463 → c ≤ 19463 → d ≤ 19463 →
  a % 21 ∈ ([5, 17, 20] : List ℕ) → b % 21 ∈ ([5, 17, 20] : List ℕ) →
  c % 21 ∈ ([5, 17, 20] : List ℕ) → d % 21 = 14 →
  a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 ≠ 7373170279850

theorem main : H1 → H2 → OMA.R_oeis_a057905_R1.H1 := by
  intro h1 h2
  refine ⟨by decide, ?_⟩
  rintro ⟨a, b, c, d, _, _, _, _, he⟩
  have ha := cube_bound a (by omega)
  have hb := cube_bound b (by omega)
  have hc := cube_bound c (by omega)
  have hd := cube_bound d (by omega)
  have mods : a ^ 3 % 9 = 8 ∧ b ^ 3 % 9 = 8 ∧ c ^ 3 % 9 = 8 ∧ d ^ 3 % 9 = 8 := by
    let r (x : ℕ) : Fin 9 := ⟨x ^ 3 % 9, Nat.mod_lt _ (by decide)⟩
    refine patterns9 (r a) (r b) (r c) (r d) (cube9 a) (cube9 b) (cube9 c) (cube9 d) ?_
    exact (sum_residues (a ^ 3) (b ^ 3) (c ^ 3) (d ^ 3) 9).symm.trans
      ((congrArg (fun n : ℕ => n % 9) he).trans (by decide))
  have hA := root21 a (root3 a mods.1)
  have hB := root21 b (root3 b mods.2.1)
  have hC := root21 c (root3 c mods.2.2.1)
  have hD := root21 d (root3 d mods.2.2.2)
  have shapes :
      (a ^ 3 % 7 = 1 ∧ b ^ 3 % 7 = 1 ∧ c ^ 3 % 7 = 1 ∧ d ^ 3 % 7 = 1) ∨
      (a ^ 3 % 7 = 0 ∧ b ^ 3 % 7 = 6 ∧ c ^ 3 % 7 = 6 ∧ d ^ 3 % 7 = 6) ∨
      (a ^ 3 % 7 = 6 ∧ b ^ 3 % 7 = 0 ∧ c ^ 3 % 7 = 6 ∧ d ^ 3 % 7 = 6) ∨
      (a ^ 3 % 7 = 6 ∧ b ^ 3 % 7 = 6 ∧ c ^ 3 % 7 = 0 ∧ d ^ 3 % 7 = 6) ∨
      (a ^ 3 % 7 = 6 ∧ b ^ 3 % 7 = 6 ∧ c ^ 3 % 7 = 6 ∧ d ^ 3 % 7 = 0) := by
    let r (x : ℕ) : Fin 7 := ⟨x ^ 3 % 7, Nat.mod_lt _ (by decide)⟩
    refine patterns7 (r a) (r b) (r c) (r d) (cube7 a) (cube7 b) (cube7 c) (cube7 d) ?_
    exact (sum_residues (a ^ 3) (b ^ 3) (c ^ 3) (d ^ 3) 7).symm.trans
      ((congrArg (fun n : ℕ => n % 7) he).trans (by decide))
  rcases shapes with ⟨a', b', c', d'⟩ | ⟨a', b', c', d'⟩ | ⟨a', b', c', d'⟩ |
    ⟨a', b', c', d'⟩ | ⟨a', b', c', d'⟩
  · exact h1 a b c d ha hb hc hd (hA.2.1 a') (hB.2.1 b') (hC.2.1 c') (hD.2.1 d') he
  · exact h2 b c d a hb hc hd ha (hB.2.2 b') (hC.2.2 c') (hD.2.2 d') (hA.1 a') (by omega)
  · exact h2 a c d b ha hc hd hb (hA.2.2 a') (hC.2.2 c') (hD.2.2 d') (hB.1 b') (by omega)
  · exact h2 a b d c ha hb hd hc (hA.2.2 a') (hB.2.2 b') (hD.2.2 d') (hC.1 c') (by omega)
  · exact h2 a b c d ha hb hc hd (hA.2.2 a') (hB.2.2 b') (hC.2.2 c') (hD.1 d') he

end OMA.R_oeis_a057905_R1_H1_R1
