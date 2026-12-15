-- trureturing-ref: d42b0b4381e810d88f584f20c48f633d1a523d05
import Target
import D5.S3.Arith.GoldenApparition

theorem e8cfb_block (i k : ℕ) :
    fibBlock (i + 1) k + Nat.fib i * Nat.fib (i + 1) =
      Nat.fib (i + k) * Nat.fib (i + k + 1) := by
  induction k with
  | zero => simp [fibBlock]
  | succ k ih =>
    unfold fibBlock at ih ⊢
    rw [Finset.sum_range_succ]
    have h2 : Nat.fib (i + (k + 1) + 1) = Nat.fib (i + k) + Nat.fib (i + k + 1) := by
      rw [show i + (k + 1) + 1 = (i + k) + 2 by ring]
      exact Nat.fib_add_two
    rw [h2, show i + 1 + k = i + k + 1 by ring, show i + (k + 1) = i + k + 1 by ring]
    nlinarith [ih]

theorem e8cfb_dich (p : ℕ) (hp : p.Prime) (h5 : p ≠ 5) :
    p ∣ Nat.fib (p - 1) ∨ p ∣ Nat.fib (p + 1) := by
  have hnd : ¬ p ∣ 5 := fun h => h5 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp h)
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨h0, -⟩ := D5.S3.Arith.GoldenApparition.fibonacci_apparition_entry_point hp hnd
  have hne : ((p : ℤ) : ZMod 5) ≠ 0 := by
    intro h
    rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff] at h
    exact h5 ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp h).symm
  rcases legendreSym.eq_one_or_neg_one 5 hne with hl | hl
  · left
    rw [hl] at h0
    have e : ((p : ℤ) - 1) = ((p - 1 : ℕ) : ℤ) := by have := hp.one_le; omega
    rw [e, Int.fib_natCast, Int.cast_natCast, ZMod.natCast_eq_zero_iff] at h0
    exact h0
  · right
    rw [hl] at h0
    have e : ((p : ℤ) - -1) = ((p + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e, Int.fib_natCast, Int.cast_natCast, ZMod.natCast_eq_zero_iff] at h0
    exact h0

theorem wishpool_solution : wishpool_target_prop := by
  intro p hp
  refine ⟨hp.one_le, ?_⟩
  by_cases h5 : p = 5
  · subst h5
    refine ⟨1, le_refl 1, ?_⟩
    simp [fibBlock, Finset.sum_range_succ, Nat.fib_add_two]
  · rcases e8cfb_dich p hp h5 with h | h
    · have h2 := hp.two_le
      refine ⟨p - 1, by omega, ?_⟩
      have hb := e8cfb_block (p - 2) p
      rw [show p - 2 + 1 = p - 1 by omega] at hb
      have hd1 : p ∣ Nat.fib (p - 2 + p) :=
        h.trans (Nat.fib_dvd _ _ ⟨2, by omega⟩)
      have hd2 : p ∣ Nat.fib (p - 2) * Nat.fib (p - 1) := Dvd.dvd.mul_left h _
      have hs : p ∣ Nat.fib (p - 2) * Nat.fib (p - 1) + fibBlock (p - 1) p := by
        rw [add_comm, hb]
        exact Dvd.dvd.mul_right hd1 _
      exact (Nat.dvd_add_right hd2).mp hs
    · refine ⟨1, le_refl 1, ?_⟩
      have hb := e8cfb_block 0 p
      simp only [Nat.fib_zero, zero_mul, add_zero, zero_add] at hb
      rw [hb]
      exact Dvd.dvd.mul_left h _
