module

public import Proofs.Roth.OddPrimeExcess

/-! The excess of the alternating tile above its zero row counts each odd square twice. -/
@[expose] public section
namespace PowerPatterns
open Finset

/-- The nonzero odd quadratic residues among the representatives 1,3,…,p−2,
indexed by their position j in that list. -/
def oddSquareIndices (p : ℕ) [Fact p.Prime] : Finset ℕ :=
  (range (p/2)).filter (fun j ↦ legendreSym p (2*(j:ℤ)+1) = 1)

/-- Every odd quadratic residue supplies two ordered hits, in addition to the zero row. -/
theorem alternating_half_prime_double_odd_squares (p : ℕ) [Fact p.Prime] (h4 : p%4=3) :
    periodHits p (monoCell p (p/2) alternatingColour) - (p:ℤ) =
      2 * ((oddSquareIndices p).card : ℤ) := by
  let m := p/2
  let f (j : ℕ) : ℤ := if legendreSym p (2*(j:ℤ)+1) = 1 then 1 else 0
  have hc : ((oddSquareIndices p).card : ℤ) = ∑ j ∈ range m, f j := by
    simp [oddSquareIndices, m, f]
  rw [alternating_half_prime_excess p h4, hc, ← sum_range_reflect f m]
  have pair (j : ℕ) (hj : j ∈ range m) :
      1-legendreSym p 2 * legendreSym p (j+1 : ℕ) = 2*f (m-1-j) := by
    have hlt := mem_range.mp hj
    have hmp : p=2*m+1 := by dsimp [m]; omega
    have h0 : ((j+1 : ℕ) : ZMod p) ≠ 0 := by
      intro he
      have := (ZMod.natCast_eq_zero_iff _ _).mp he
      have := Nat.le_of_dvd (by omega : 0<j+1) this
      omega
    have h2n : ((2:ℕ) : ZMod p) ≠ 0 := by
      intro he
      have := (ZMod.natCast_eq_zero_iff _ _).mp he
      have := Nat.le_of_dvd (by decide : 0<2) this
      omega
    have h2 : ((2:ℤ) : ZMod p) ≠ 0 := by
      simpa only [Int.cast_ofNat, Nat.cast_ofNat] using h2n
    have hshift : 2*((m-1-j:ℕ):ℤ)+1 = (p:ℤ) - 2*(j+1:ℕ) := by omega
    have hchar : legendreSym p (2*((m-1-j:ℕ):ℤ)+1) =
        - (legendreSym p 2 * legendreSym p (j+1:ℕ)) := by
      rw [hshift]
      have hred : legendreSym p ((p:ℤ) - 2*(j+1:ℕ)) =
          legendreSym p (-(2*((j+1:ℕ):ℤ))) := by
        unfold legendreSym
        congr 1
        push_cast
        simp
      rw [hred, legendreSym.at_neg (by omega : p ≠ 2), ZMod.χ₄_nat_three_mod_four h4,
        legendreSym.mul]
      ring
    have hj0 : (((j+1:ℕ):ℤ) : ZMod p) ≠ 0 := by simpa only [Int.cast_natCast] using h0
    rcases legendreSym.eq_one_or_neg_one p h2 with h|h <;>
      rcases legendreSym.eq_one_or_neg_one p hj0 with g|g <;>
      simp only [f, hchar, h, g] <;> norm_num
  have hsum := sum_congr rfl pair
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at hsum
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at hsum
  dsimp only [m] at *
  linarith

/-- At primes congruent to seven modulo eight, the even count cannot attain
the integral upper ceiling. -/
theorem alternating_half_prime_strict_of_seven (p : ℕ) [Fact p.Prime] (h8 : p%8=7)
    (hupper : 4 * (periodHits p (monoCell p (p/2) alternatingColour) - (p:ℤ)) ≤ 3*(p:ℤ)-1) :
    4 * (periodHits p (monoCell p (p/2) alternatingColour) - (p:ℤ)) < 3*(p:ℤ)-1 := by
  have h4 : p%4=3 := by omega
  rw [alternating_half_prime_double_odd_squares p h4] at hupper ⊢
  omega

#print axioms alternating_half_prime_double_odd_squares
#print axioms alternating_half_prime_strict_of_seven
end PowerPatterns
