module

public import Proofs.Roth.PrimePeriod

/-! Exact count for the alternating prime-period coloring in half the Fermat degree.
The two possible long shifts wrap at opposite ends of the interval of residues. -/
@[expose] public section
namespace PowerPatterns
open Finset

/-- Nonzero step residues for which a monochromatic starting point exists. -/
def oddPrimeSteps (p k : ℕ) : Finset ℕ :=
  (range p).filter (fun d => d ≠ 0 ∧
    ((d^k % p = 1 ∧ d%2=1) ∨ (d^k % p = p-1 ∧ d%2=0)))

theorem half_power_sign {p k d : ℕ} (hp : p.Prime) (_hodd : Odd p) (hk : 2*k=p-1)
    (hd : 0<d) (hlt : d<p) : d^k % p=1 ∨ d^k % p=p-1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h := Nat.ModEq.pow_card_sub_one_eq_one hp (Nat.coprime_of_lt_prime hd.ne' hlt hp).symm
  have hsq : ((d:ZMod p)^k)^2=1 := by
    rw [←pow_mul, Nat.mul_comm k 2, hk]
    simpa using (ZMod.natCast_eq_natCast_iff ..).mpr h
  have hm : ((p-1 : ℕ):ZMod p) = -1 := by rw [Nat.cast_sub hp.one_le]; simp
  rcases sq_eq_one_iff.mp hsq with he|he
  · left
    have eq : ((d^k:ℕ):ZMod p) = ((1:ℕ):ZMod p) := by simpa using he
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] using (ZMod.natCast_eq_natCast_iff ..).mp eq
  · right
    have eq : ((d^k:ℕ):ZMod p) = ((p-1:ℕ):ZMod p) := by simpa only [hm,Nat.cast_pow] using he
    simpa [Nat.ModEq, Nat.mod_eq_of_lt (show p-1<p by have := hp.pos; omega)]
      using (ZMod.natCast_eq_natCast_iff ..).mp eq

private theorem cell_forward {p k d x : ℕ} (hp : p.Prime) (hodd : Odd p) (hd : 0<d)
    (hlt : d<p) (hx : x<p) (hs : d^k%p=1) :
    monoCell p k alternatingColour d x = if x=p-1 ∧ d%2=1 then 1 else 0 := by
  have hs' : d^k ≡ 1 [MOD p] := by simpa [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] using hs
  have hadd : (x+d^k)%p=(x+1)%p := hs'.add_left x
  obtain ⟨m, hm⟩ := hodd
  unfold monoCell alternatingColour
  rw [hadd, Nat.mod_eq_of_lt hx]
  by_cases he : x=p-1
  · have h1 : (x+1)%p=0 := by rw [show x+1=p by omega, Nat.mod_self]
    have h2 : (x+d)%p=d-1 := by
      rw [show x+d=p+(d-1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [h1,h2]
    simp [he, show (p-1)%2=0 by omega]
    omega
  · simp [he,Nat.mod_eq_of_lt (show x+1<p by omega)]
    omega

private theorem cell_backward {p k d x : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hlt : d<p) (hx : x<p) (hs : d^k%p=p-1) :
    monoCell p k alternatingColour d x = if x=0 ∧ d%2=0 then 1 else 0 := by
  have hp0 := hp.pos
  have hs' : d^k ≡ p-1 [MOD p] := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt (show p-1<p by omega)] using hs
  have hadd : (x+d^k)%p=(x+(p-1))%p := hs'.add_left x
  obtain ⟨m, hm⟩ := hodd
  unfold monoCell alternatingColour
  rw [hadd, Nat.mod_eq_of_lt hx]
  by_cases hzero : x=0
  · subst x
    simp [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (show p-1<p by omega), show (p-1)%2=0 by omega]
  · have h1 : (x+(p-1))%p=x-1 := by
      rw [show x+(p-1)=p+(x-1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    simp [h1,hzero]
    omega

theorem half_prime_row {p k d : ℕ} (hp : p.Prime) (hodd : Odd p) (hk : 2*k=p-1) (hd : d<p) :
    (∑ x ∈ range p, monoCell p k alternatingColour d x) =
      (if d=0 then (p:ℤ) else 0) + (if d ∈ oddPrimeSteps p k then 1 else 0) := by
  have hpt := hp.two_le
  have hodd' := hodd
  obtain ⟨m,hm⟩ := hodd'
  by_cases h0 : d=0
  · subst d; simp [monoCell, zero_pow (show k≠0 by omega), oddPrimeSteps]
  · rcases half_power_sign hp hodd hk (by omega) hd with hs|hs
    · rw [sum_congr rfl (fun x (hh:x ∈ range p) => cell_forward hp hodd (Nat.pos_of_ne_zero h0) hd (mem_range.mp hh) hs)]
      by_cases h : d%2=1 <;> simp [h,oddPrimeSteps,hd,h0,hs,show (1:ℕ)≠p-1 by omega,
        show p-1<p by omega]
    · rw [sum_congr rfl (fun x (hh:x ∈ range p) => cell_backward hp hodd hd (mem_range.mp hh) hs)]
      by_cases h : d%2=0 <;> simp [h,oddPrimeSteps,hd,h0,hs,show p-1≠1 by omega,hp.pos]

theorem half_prime_tile {p k : ℕ} (hp : p.Prime) (hodd : Odd p) (hk : 2*k=p-1) :
    periodHits p (monoCell p k alternatingColour) = (p:ℤ)+(oddPrimeSteps p k).card := by
  unfold periodHits prefixSum
  rw [sum_congr rfl (fun d (hd : d ∈ range p) => half_prime_row hp hodd hk (mem_range.mp hd)), sum_add_distrib]
  simp [hp.pos, oddPrimeSteps]
  congr 1
  ext x
  simp

theorem half_prime_tile_le {p k : ℕ} (hp : p.Prime) (hodd : Odd p) (hk : 2*k=p-1) :
    periodHits p (monoCell p k alternatingColour) ≤ 2*(p:ℤ)-1 := by
  rw [half_prime_tile hp hodd hk]
  have hs : oddPrimeSteps p k ⊆ (range p).erase 0 := by
    intro x hx
    simp only [oddPrimeSteps,mem_filter] at hx
    exact mem_erase.mpr ⟨hx.2.1,hx.1⟩
  have hle := card_le_card hs
  rw [card_erase_of_mem (mem_range.mpr hp.pos),card_range] at hle
  have := hp.pos
  omega

#print axioms half_prime_tile
#print axioms half_prime_tile_le
end PowerPatterns
