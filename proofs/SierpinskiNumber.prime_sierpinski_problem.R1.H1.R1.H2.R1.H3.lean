import OMAReductions.R_SierpinskiNumber_prime_sierpinski_problem_R1_H1_R1_H2_R1

/-! Proth's theorem with base 3 for the 19 primes `k * 2 ^ n + 1` of the earlier proof of this step
(commit 3c156caecb7, revised in e4a40c5a2fe), whose `k`, `n`, base and certificate lemma are kept. The
intermediate residues of each square chain are no longer listed: the kernel runs the whole chain, in
blocks of 2048 squarings (`bl` evaluates each block before the next, so no deeply nested term is built). -/

namespace ProthChain

def sc (m : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | t + 1, x => sc m t (Nat.mod (Nat.mul x x) m)

def bl (m : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | q + 1, x => bif Nat.beq x 0 then 0 else bl m q (sc m 2048 x)

theorem cast_mod {d m : ℕ} (hd : d ∣ m) (x : ℕ) : ((x % m : ℕ) : ZMod d) = x := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ hd]

theorem cast_sc {d m : ℕ} (hd : d ∣ m) (t x : ℕ) :
    ((sc m t x : ℕ) : ZMod d) = (x : ZMod d) ^ (2 ^ t) := by
  induction t generalizing x with
  | zero => simp [sc]
  | succ t ih =>
    rw [sc, show Nat.mod (Nat.mul x x) m = x * x % m from rfl, ih, cast_mod hd, Nat.cast_mul, ← pow_two,
      ← pow_mul, pow_succ']

theorem cast_bl {d m : ℕ} (hd : d ∣ m) (q x : ℕ) :
    ((bl m q x : ℕ) : ZMod d) = (x : ZMod d) ^ (2 ^ (2048 * q)) := by
  induction q generalizing x with
  | zero => simp [bl]
  | succ q ih =>
    rcases x with _ | x
    · simp [bl]
    · show ((bl m q (sc m 2048 (x + 1)) : ℕ) : ZMod d) = _
      rw [ih, cast_sc hd, ← pow_mul, ← pow_add, show 2048 + 2048 * q = 2048 * (q + 1) by ring]

theorem prime_of_certificate (k t a : ℕ) (hk : 0 < k) (hsize : k < 2 ^ (t + 1))
    (hc : let m := k * 2 ^ (t + 1) + 1
          sc m (t % 2048) (bl m (t / 2048) (a ^ k % m)) + 1 = m) :
    (k * 2 ^ (t + 1) + 1).Prime := by
  let m := k * 2 ^ (t + 1) + 1
  change m.Prime
  change sc m (t % 2048) (bl m (t / 2048) (a ^ k % m)) + 1 = m at hc
  have hm : 0 < m := by dsimp [m]; omega
  have hm' : 1 < m := by
    dsimp [m]
    have hpos : 0 < k * 2 ^ (t + 1) := by positivity
    omega
  by_contra hn
  let d := m.minFac
  have hd : d.Prime := Nat.minFac_prime hm'.ne'
  have hdm : d ∣ m := Nat.minFac_dvd m
  have hmOdd : m % 2 = 1 := by
    dsimp [m]
    rw [pow_succ, ← Nat.mul_assoc]
    omega
  have hd2 : 2 < d := by
    refine lt_of_le_of_ne hd.two_le ?_
    intro h
    have h2m : 2 ∣ m := h ▸ hdm
    simp [Nat.dvd_iff_mod_eq_zero, hmOdd] at h2m
  let : Fact d.Prime := ⟨hd⟩
  let : Fact (2 < d) := ⟨hd2⟩
  let x : ZMod d := (a : ZMod d) ^ k
  have hneg : x ^ (2 ^ t) = -1 := by
    have h := congrArg (fun j : ℕ => (j : ZMod d)) hc
    push_cast at h
    have e (y : ZMod d) : (y ^ 2 ^ (2048 * (t / 2048))) ^ 2 ^ (t % 2048) = y ^ 2 ^ t := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [cast_sc hdm, cast_bl hdm, cast_mod hdm, Nat.cast_pow, e,
      (ZMod.natCast_eq_zero_iff _ _).mpr hdm] at h
    exact eq_neg_of_add_eq_zero_left h
  have hx : x ^ (2 ^ (t + 1)) = 1 := by
    rw [pow_succ, pow_mul, hneg]
    norm_num
  have hx0 : x ≠ 0 := by
    rintro h
    simp [h] at hx
  have ho : orderOf x = 2 ^ (t + 1) := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by positivity) hx
    intro p hp hpd
    have hp2 : p = 2 :=
      (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hpd)
    subst p
    rw [pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2), hneg]
    exact ZMod.neg_one_ne_one
  have hle : 2 ^ (t + 1) ≤ d - 1 :=
    Nat.le_of_dvd (by omega) (ho ▸ ZMod.orderOf_dvd_card_sub_one hx0)
  have hs := Nat.minFac_sq_le_self hm hn
  change d ^ 2 ≤ m at hs
  have hstrict : m < d ^ 2 := by
    have hb : (2 ^ (t + 1) : ℕ) + 1 ≤ d := by omega
    have hsquare := Nat.mul_le_mul hb hb
    have hkbound : k * 2 ^ (t + 1) ≤ 2 ^ (t + 1) * 2 ^ (t + 1) :=
      Nat.mul_le_mul_right _ hsize.le
    dsimp [m]
    nlinarith
  omega

end ProthChain

open ProthChain in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_SierpinskiNumber_prime_sierpinski_problem_R1_H1_R1_H2_R1.H3 := by
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, by decide, prime_of_certificate 2897 9714 3 (by decide) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨_, by decide, prime_of_certificate 54001 16651 3 (by decide) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨_, by decide, prime_of_certificate 67759 10401 3 (by decide) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨_, by decide, prime_of_certificate 85711 12695 3 (by decide) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨_, by decide, prime_of_certificate 86869 11541 3 (by decide) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨_, by decide, prime_of_certificate 100999 9737 3 (by decide) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨_, by decide, prime_of_certificate 106279 9437 3 (by decide) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨_, by decide, prime_of_certificate 113989 9301 3 (by decide) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨_, by decide, prime_of_certificate 119033 9060 3 (by decide) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨_, by decide, prime_of_certificate 130337 11562 3 (by decide) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨_, by decide, prime_of_certificate 139201 14751 3 (by decide) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨_, by decide, prime_of_certificate 175699 8581 3 (by decide) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨_, by decide, prime_of_certificate 202879 9261 3 (by decide) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨_, by decide, prime_of_certificate 218447 12666 3 (by decide) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨_, by decide, prime_of_certificate 222379 12841 3 (by decide) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨_, by decide, prime_of_certificate 239273 8236 3 (by decide) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨_, by decide, prime_of_certificate 254753 8676 3 (by decide) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨_, by decide, prime_of_certificate 267893 12236 3 (by decide) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨_, by decide, prime_of_certificate 269041 10667 3 (by decide) (by decide +kernel) (by decide +kernel)⟩
