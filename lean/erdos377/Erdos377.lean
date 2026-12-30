import Mathlib

/-!
# Local estimates for nondividing primes

The reciprocal sum is copied from FormalConjectures/ErdosProblems/377.lean,
blob ba77bd7df98a97e6eca1b5fd870683b4cf175e4f (Formal Conjectures Authors,
Apache 2.0). No results about the mean or about exceptional sets are assumed.
-/

open Finset

namespace Erdos377

noncomputable abbrev sumInvPrimesNotDvdCentralBinom (n : ℕ) : ℝ :=
  ∑ p ∈ Finset.Icc 1 n with p.Prime, if p ∣ n.centralBinom then 0 else (1 : ℝ) / p

/-- Kummer's half-period condition, including n = 0 and p = 2. -/
theorem missing_iff {p n : ℕ} (hp : p.Prime) :
    ¬p ∣ n.centralBinom ↔ ∀ j : ℕ, 2 * (n % p ^ j) < p ^ j := by
  have hc : ∀ b, Nat.log p (n+n) < b →
      n.centralBinom.factorization p =
        #{i ∈ Ico 1 b | p ^ i ≤ n % p ^ i + n % p ^ i} := by
    intro b hb
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hb]
  constructor
  · intro hn j
    by_cases hj : j = 0
    · simp [hj, Nat.mod_one]
    by_contra! h
    let b := Nat.log p (n+n) + j + 1
    apply hn
    apply Nat.dvd_of_factorization_pos
    rw [hc b (by unfold b; omega)]
    exact (card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_Ico.mpr (by unfold b; omega),
      by rwa [two_mul] at h⟩⟩).ne'
  · intro h hdiv
    have e := hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero n) hdiv
    rw [hc _ (Nat.lt_succ_self _)] at e
    obtain ⟨i, hi⟩ := card_pos.mp e
    exact (not_le.mpr (h i)) (by rw [two_mul]; exact (mem_filter.mp hi).2)

private def boxes (p : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | j + 1 => (boxes p j ×ˢ range ((p + 1) / 2)).image (fun t => t.1 + p^j * t.2)

private theorem boxes_size (p j : ℕ) : #(boxes p j) ≤ ((p + 1) / 2)^j := by
  induction j with
  | zero => simp [boxes]
  | succ j ih =>
    rw [boxes, pow_succ]
    apply card_image_le.trans
    rw [card_product, card_range]
    exact Nat.mul_le_mul_right _ ih

private theorem boxes_mem {p n : ℕ} (hp : p.Prime) (hn : ¬p ∣ n.centralBinom) (j : ℕ) :
    n % p^j ∈ boxes p j := by
  induction j with
  | zero => simp [boxes, Nat.mod_one]
  | succ j ih =>
    have h := (missing_iff hp).mp hn (j+1)
    rw [pow_succ] at h
    let r := n % (p^j * p)
    have hq : r / p^j < (p+1)/2 := by
      have hlt : 2 * (r / p^j) < p := by
        apply Nat.lt_of_mul_lt_mul_left (a := p^j)
        rw [mul_left_comm]
        exact (Nat.mul_le_mul_left 2 (Nat.mul_div_le r (p^j))).trans_lt h
      omega
    rw [boxes, pow_succ]
    refine mem_image.mpr ⟨(n % p^j, r / p^j), mem_product.mpr ⟨ih, mem_range.mpr hq⟩, ?_⟩
    simpa [r, Nat.mod_mul_right_mod] using Nat.mod_add_div r (p^j)

/-- The number of indices missing p in an arbitrary translated interval. -/
def count (p X H : ℕ) : ℕ := #{i ∈ range H | ¬p ∣ (X+i).centralBinom}

theorem count_le_boxes {p : ℕ} (hp : p.Prime) (X H k : ℕ) :
    count p X H ≤ (H / p^k + 1) * ((p+1)/2)^k := by
  let m := p^k
  let t := range (H/m + 1) ×ˢ boxes p k
  apply le_trans (b := #t)
  · apply card_le_card_of_injOn (fun i => (i/m, (X+i)%m))
    · intro i hi
      obtain ⟨hi, h⟩ := mem_filter.mp hi
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_range.mp hi).le)), boxes_mem hp h k⟩
    · intro i _ j _ he
      obtain ⟨hq,hr⟩ := Prod.mk.inj he
      have hr' : i % m = j % m := Nat.ModEq.add_left_cancel' X hr
      have hc := Nat.mod_add_div i m
      rwa [hr', hq, Nat.mod_add_div, eq_comm] at hc
  · unfold t
    rw [card_product, card_range]
    exact Nat.mul_le_mul_left _ (boxes_size p k)

theorem count_le {p H k : ℕ} (hp : p.Prime) (X : ℕ) (hk : p^k ≤ H) :
    (count p X H : ℝ) ≤ 2 * H * (2/3 : ℝ)^k := by
  have hp2 := hp.two_le
  have hm : 0 < p^k := pow_pos hp.pos _
  have hdiv : (H/p^k + 1) * p^k ≤ 2 * H := by
    rw [add_mul, one_mul, mul_comm (H / _)]
    have := Nat.mul_div_le H (p^k)
    omega
  have hb : ((p+1)/2 : ℕ) * 3 ≤ 2*p := by omega
  have hb' : (↑((p+1)/2 : ℕ) : ℝ) ≤ (2/3 : ℝ)*p := by
    have : (↑((p+1)/2 : ℕ) : ℝ) * 3 ≤ 2*p := by exact_mod_cast hb
    linarith
  calc
    _ ≤ (↑(H/p^k + 1 : ℕ) : ℝ) * (↑((p+1)/2 : ℕ) : ℝ)^k := by
      exact_mod_cast count_le_boxes hp X H k
    _ ≤ (↑(H/p^k + 1 : ℕ) : ℝ) * ((2/3 : ℝ)*p)^k := by gcongr
    _ = ((↑(H/p^k + 1 : ℕ) : ℝ) * (p : ℝ)^k) * (2/3 : ℝ)^k := by rw [mul_pow]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast hdiv

private theorem floor_weight {p H : ℕ} (hp : p.Prime) (hle : p ≤ H) :
    (H : ℝ) / p ≤ 2 * (H.factorial.factorization p : ℝ) := by
  have hd : H / p ≤ H.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (b := Nat.log p H + 2) (by omega)]
    simpa using single_le_sum (s := Ico 1 (Nat.log p H + 2)) (f := fun i => H / p^i)
      (fun i _ => Nat.zero_le _) (show 1 ∈ Ico 1 (Nat.log p H + 2) from mem_Ico.mpr (by omega))
  have hd1 : 1 ≤ H / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa)
  have hc : H ≤ 2 * H.factorial.factorization p * p := calc
    H ≤ p * (H/p + 1) := (Nat.lt_mul_div_succ H hp.pos).le
    _ ≤ p * (2 * H.factorial.factorization p) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := mul_comm _ _
  apply (div_le_iff₀ (by exact_mod_cast hp.pos : 0 < (p : ℝ))).mpr
  exact_mod_cast hc

/-- An elementary logarithmic budget, valid on any subset of the primes up to H. -/
theorem log_budget {s : Finset ℕ} {H : ℕ} (hH : 0 < H)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ p ≤ H) :
    ∑ p ∈ s, Real.log p / p ≤ 2 * Real.log H := by
  have hpos : 0 < (H : ℝ) := by exact_mod_cast hH
  let f := fun p : ℕ => (H.factorial.factorization p : ℝ) * Real.log p
  have hprod : ∑ p ∈ H.factorial.primeFactors, f p = Real.log H.factorial := by
    have e : (H.factorial : ℝ) =
        ∏ p ∈ H.factorial.primeFactors, (p : ℝ)^H.factorial.factorization p := by
      exact_mod_cast Nat.prod_primeFactors_pow_factorization (Nat.factorial_ne_zero H)
    rw [e, Real.log_prod]
    · apply sum_congr rfl
      intro p _
      exact (Real.log_pow _ _).symm
    · intro p hp
      have := (Nat.mem_primeFactors.mp hp).1.pos
      positivity
  have hsub : s ⊆ H.factorial.primeFactors := by
    intro p hp
    obtain ⟨hp', hle⟩ := hs p hp
    exact Nat.mem_primeFactors.mpr ⟨hp', Nat.dvd_factorial hp'.pos hle, Nat.factorial_ne_zero _⟩
  apply le_of_mul_le_mul_left _ hpos
  calc
    (H : ℝ) * ∑ p ∈ s, Real.log p / p ≤ 2 * ∑ p ∈ s, f p := by
      rw [mul_sum, mul_sum]
      apply sum_le_sum
      intro p hp
      obtain ⟨hp',hle⟩ := hs p hp
      have hl := Real.log_nonneg (show 1 ≤ (p : ℝ) by exact_mod_cast hp'.one_lt.le)
      unfold f
      convert mul_le_mul_of_nonneg_right (floor_weight hp' hle) hl using 1 <;> ring
    _ ≤ 2 * ∑ p ∈ H.factorial.primeFactors, f p := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro p hp _
      have hl := Real.log_nonneg (show 1 ≤ (p : ℝ) by
        exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_lt.le)
      unfold f
      positivity
    _ ≤ 2 * Real.log ((H : ℝ)^H) := by
      rw [hprod]
      have := Nat.factorial_pos H
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
        (by exact_mod_cast Nat.factorial_le_pow H)) (by norm_num)
    _ = _ := by rw [Real.log_pow]; ring

/-- Even counting all primes, every fixed power tail has bounded mass. -/
theorem power_tail {s : Finset ℕ} {n K : ℕ} (hn : 1 < n)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ p ≤ n ∧ n ≤ p^K) :
    ∑ p ∈ s, (1 : ℝ) / p ≤ 2 * K := by
  have hlog := Real.log_pos (show 1 < (n : ℝ) by exact_mod_cast hn)
  apply le_of_mul_le_mul_left _ hlog
  calc
    Real.log n * ∑ p ∈ s, (1 : ℝ) / p ≤ K * ∑ p ∈ s, Real.log p / p := by
      rw [mul_sum, mul_sum]
      apply sum_le_sum
      intro p hp
      have h := Real.log_le_log (by positivity : 0 < (n : ℝ))
        (show (n : ℝ) ≤ (p : ℝ)^K by exact_mod_cast (hs p hp).2.2)
      rw [Real.log_pow] at h
      rw [← mul_div_assoc, mul_one, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right h (by positivity)
    _ ≤ K * (2 * Real.log n) := mul_le_mul_of_nonneg_left
      (log_budget (by omega : 0 < n) (fun p hp => ⟨(hs p hp).1, (hs p hp).2.1⟩)) (by positivity)
    _ = _ := by ring

private theorem decay {K k : ℕ} (hK : 1 ≤ K) (hk : K ≤ k) :
    ((k : ℝ)+1) * (2/3 : ℝ)^k ≤ ((K : ℝ)+1) * (2/3 : ℝ)^K := by
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k h ih =>
    apply le_trans _ ih
    rw [pow_succ, Nat.cast_succ, ← mul_assoc, mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have : 1 ≤ (k : ℝ) := by exact_mod_cast hK.trans h
    linarith

private theorem count_log {p H K : ℕ} (hp : p.Prime) (X : ℕ)
    (hK : 1 ≤ K) (hk : p^K ≤ H) :
    Real.log H * count p X H ≤ (2 * H * ((K : ℝ)+1) * (2/3 : ℝ)^K) * Real.log p := by
  let k := Nat.log p H
  have hk' : K ≤ k := Nat.le_log_of_pow_le hp.one_lt hk
  have hH : 0 < H := (pow_pos hp.pos K).trans_le hk
  have hl := Real.log_nonneg (show 1 ≤ (p : ℝ) by exact_mod_cast hp.one_lt.le)
  have he : Real.log H ≤ ((k : ℝ)+1) * Real.log p := by
    have := Real.log_le_log (by positivity : 0 < (H : ℝ))
      (show (H : ℝ) ≤ (p : ℝ)^(k+1) by exact_mod_cast (Nat.lt_pow_succ_log_self hp.one_lt H).le)
    simpa [Real.log_pow] using this
  calc
    _ ≤ (((k : ℝ)+1) * Real.log p) * (2 * H * (2/3 : ℝ)^k) :=
      mul_le_mul he (count_le hp X (Nat.pow_log_le_self p hH.ne')) (by positivity) (by positivity)
    _ = (2 * (H : ℝ) * Real.log p) * (((k : ℝ)+1) * (2/3 : ℝ)^k) := by ring
    _ ≤ (2 * (H : ℝ) * Real.log p) * (((K : ℝ)+1) * (2/3 : ℝ)^K) :=
      mul_le_mul_of_nonneg_left (decay hK hk') (by positivity)
    _ = _ := by ring

/-- Missing-prime weight with a fixed set of indices, independent of the argument. -/
noncomputable def mass (s : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ p ∈ s, if p ∣ n.centralBinom then 0 else (1 : ℝ) / p

theorem sum_mass (s : Finset ℕ) (X H : ℕ) :
    ∑ i ∈ range H, mass s (X+i) = ∑ p ∈ s, (count p X H : ℝ) / p := by
  unfold mass
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  unfold count
  rw [← sum_boole, sum_div]
  apply sum_congr rfl
  intro i _
  by_cases h : p ∣ (X+i).centralBinom <;> simp [h]

/-- At every origin, the mean from primes of depth at least K decays
exponentially with K. The prime set need not depend on X. -/
theorem local_mass {s : Finset ℕ} {H K : ℕ} (X : ℕ) (hH : 1 < H) (hK : 1 ≤ K)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ p^K ≤ H) :
    ∑ i ∈ range H, mass s (X+i) ≤ 4 * H * ((K : ℝ)+1) * (2/3 : ℝ)^K := by
  have hl := Real.log_pos (show 1 < (H : ℝ) by exact_mod_cast hH)
  have hs' : ∀ p ∈ s, Nat.Prime p ∧ p ≤ H := by
    intro p hp
    obtain ⟨hp',hk⟩ := hs p hp
    exact ⟨hp', (Nat.le_self_pow (by omega : K ≠ 0) p).trans hk⟩
  let A := 2 * (H : ℝ) * ((K : ℝ)+1) * (2/3 : ℝ)^K
  rw [sum_mass]
  apply le_of_mul_le_mul_left _ hl
  calc
    _ ≤ A * ∑ p ∈ s, Real.log p / p := by
      rw [mul_sum, mul_sum]
      apply sum_le_sum
      intro p hp
      rw [← mul_div_assoc, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (count_log (hs p hp).1 X hK (hs p hp).2) (by positivity)
    _ ≤ A * (2 * Real.log H) :=
      mul_le_mul_of_nonneg_left (log_budget (by omega) hs') (by unfold A; positivity)
    _ = _ := by unfold A; ring

/-- The actual prime set in the problem, with the inclusive endpoint. -/
def survivors (n : ℕ) : Finset ℕ :=
  (Icc 1 n).filter fun p => p.Prime ∧ ¬p ∣ n.centralBinom

noncomputable def weight (s : Finset ℕ) := ∑ p ∈ s, (1 : ℝ) / p

theorem mem_survivors {n p : ℕ} :
    p ∈ survivors n ↔ p.Prime ∧ p ≤ n ∧ ¬p ∣ n.centralBinom := by
  simp only [survivors, mem_filter, mem_Icc]
  exact ⟨fun h => ⟨h.2.1,h.1.2,h.2.2⟩, fun h => ⟨⟨h.1.pos,h.2.1⟩,h.1,h.2.2⟩⟩

theorem mass_eq (s : Finset ℕ) (n : ℕ) :
    mass s n = weight (s.filter (fun p => ¬p ∣ n.centralBinom)) := by
  unfold mass weight
  rw [sum_filter]
  apply sum_congr rfl
  intro p _
  split_ifs <;> simp_all

theorem f_eq (n : ℕ) : sumInvPrimesNotDvdCentralBinom n = weight (survivors n) := by
  change mass ((Icc 1 n).filter Nat.Prime) n = _
  rw [mass_eq, filter_filter]
  rfl

theorem weight_mono {s t : Finset ℕ} (h : s ⊆ t) : weight s ≤ weight t :=
  sum_le_sum_of_subset_of_nonneg h (by intros; positivity)

private theorem split_weight (s : Finset ℕ) (q : ℕ → Prop) [DecidablePred q] :
    weight s = weight (s.filter q) + weight (s.filter (fun p => ¬q p)) :=
  (sum_filter_add_sum_filter_not s q (fun p => (1 : ℝ) / p)).symm

/-- A bound for the full, variable-cutoff sum averaged over intervals of
arbitrary origin and length at least a fixed power of the right endpoint. -/
theorem full_interval {X H k : ℕ} (hH : 1 < H) (hx : X+H ≤ H^k + 1) :
    ∑ i ∈ range H, sumInvPrimesNotDvdCentralBinom (X+i) ≤
      H * (16/3 + 2 * (k : ℝ)) := by
  let s := (Icc 1 H).filter Nat.Prime
  have hs : ∀ p ∈ s, Nat.Prime p ∧ p^1 ≤ H := by
    intro p hp
    exact ⟨(mem_filter.mp hp).2, by rw [pow_one]; exact (mem_Icc.mp (mem_filter.mp hp).1).2⟩
  have h := local_mass X hH le_rfl hs
  calc
    _ ≤ ∑ i ∈ range H, (mass s (X+i) + 2 * (k : ℝ)) := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      rw [f_eq, split_weight _ (fun p => p ≤ H), mass_eq]
      apply add_le_add
      · apply weight_mono
        intro p hp
        obtain ⟨hmem, hle⟩ := mem_filter.mp hp
        obtain ⟨hp',_,hd⟩ := mem_survivors.mp hmem
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp'.pos,hle⟩,hp'⟩,hd⟩
      · by_cases hn : 1 < X+i
        · apply power_tail hn
          intro p hp
          obtain ⟨hm,hgt⟩ := mem_filter.mp hp
          obtain ⟨hp',hle,_⟩ := mem_survivors.mp hm
          exact ⟨hp', hle, le_trans (by omega : X+i ≤ H^k) (Nat.pow_le_pow_left (by omega) k)⟩
        · have e : survivors (X+i) = ∅ := by
            apply eq_empty_of_forall_notMem
            intro p hp
            obtain ⟨hp',hle,_⟩ := mem_survivors.mp hp
            exact hn (hp'.one_lt.trans_le hle)
          rw [e]
          simp [weight]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      norm_num at h
      linarith

private theorem forward {p n i H : ℕ} (hp : p.Prime) (hn : ¬p ∣ n.centralBinom)
    (hbig : 4*H < p) (hr : n % p < H) (hi : i ≤ H) : ¬p ∣ (n+i).centralBinom := by
  apply (missing_iff hp).mpr
  intro j
  cases j with
  | zero => simp [Nat.mod_one]
  | succ j =>
    have h := (missing_iff hp).mp hn (j+1)
    let m := p^(j+1)
    have hq : 2 * ((n%m)/p) < p^j := by
      apply Nat.lt_of_mul_lt_mul_left (a := p)
      rw [mul_left_comm, ← pow_succ']
      exact (Nat.mul_le_mul_left 2 (Nat.mul_div_le (n%m) p)).trans_lt h
    have hh := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hq)
    rw [Nat.succ_eq_add_one, mul_add, mul_one, mul_left_comm, ← pow_succ'] at hh
    have hd := Nat.mod_add_div (n%m) p
    have dvd : p ∣ m := dvd_pow_self p (Nat.succ_ne_zero _)
    rw [Nat.mod_mod_of_dvd _ dvd] at hd
    change 2 * ((n+i)%m) < m
    rw [← Nat.mod_add_mod]
    exact (Nat.mul_le_mul_left 2 (Nat.mod_le _ _)).trans_lt (by unfold m at *; omega)

private theorem backward {p n i : ℕ} (hp : p.Prime) (hn : ¬p ∣ n.centralBinom)
    (hi : i ≤ n % p) : ¬p ∣ (n-i).centralBinom := by
  apply (missing_iff hp).mpr
  intro j
  cases j with
  | zero => simp [Nat.mod_one]
  | succ j =>
    have hr : i ≤ n % p^(j+1) := by
      apply le_trans hi
      have dvd : p ∣ p^(j+1) := dvd_pow_self p (Nat.succ_ne_zero _)
      exact (Nat.mod_mod_of_dvd n dvd).symm.le.trans (Nat.mod_le _ _)
    rw [← Nat.mod_sub_of_le hr]
    exact (Nat.mul_le_mul_left 2 (Nat.sub_le _ _)).trans_lt ((missing_iff hp).mp hn _)

/-- The portion above 4H splits into primes that persist throughout the
next H steps and primes that persist throughout the previous H steps.
In particular one whole block retains at least half the excess. -/
theorem persists (n H : ℕ) :
    ∃ a : ℕ, ∃ s : Finset ℕ, (a = n ∨ a = n-H) ∧
      (∀ p ∈ s, 4*H < p) ∧ (∀ i ≤ H, s ⊆ survivors (a+i)) ∧
      sumInvPrimesNotDvdCentralBinom n ≤ weight (Icc 1 (4*H)) + 2 * weight s := by
  let t := (survivors n).filter (fun p => ¬p ≤ 4*H)
  let r := t.filter (fun p => n%p < H)
  let l := t.filter (fun p => ¬n%p < H)
  have he : sumInvPrimesNotDvdCentralBinom n ≤ weight (Icc 1 (4*H)) + (weight r + weight l) := by
    rw [f_eq, split_weight _ (fun p => p ≤ 4*H)]
    apply add_le_add
    · apply weight_mono
      intro p hp
      obtain ⟨hm,hp'⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(mem_survivors.mp hm).1.pos,hp'⟩
    · exact (split_weight t (fun p => n%p < H)).le
  have ht : ∀ p ∈ t, 4*H < p := fun p hp => lt_of_not_ge (mem_filter.mp hp).2
  rcases le_total (weight l) (weight r) with h | h
  · refine ⟨n, r, Or.inl rfl, fun p hp => ht p (mem_filter.mp hp).1, ?_, by linarith⟩
    intro i hi p hp
    obtain ⟨hm,hr⟩ := mem_filter.mp hp
    obtain ⟨hp',hle,hd⟩ := mem_survivors.mp (mem_filter.mp hm).1
    exact mem_survivors.mpr ⟨hp', by omega, forward hp' hd (ht p hm) hr hi⟩
  · refine ⟨n-H, l, Or.inr rfl, fun p hp => ht p (mem_filter.mp hp).1, ?_, by linarith⟩
    intro i hi p hp
    obtain ⟨hm,hr⟩ := mem_filter.mp hp
    obtain ⟨hp',hle,hd⟩ := mem_survivors.mp (mem_filter.mp hm).1
    have hq : 1 ≤ n/p := (Nat.le_div_iff_mul_le hp'.pos).mpr (by simpa)
    have hmul := Nat.mul_le_mul_left p hq
    rw [mul_one] at hmul
    have := Nat.mod_add_div n p
    have e : n-H+i = n-(H-i) := by omega
    exact mem_survivors.mpr ⟨hp', by omega, by rw [e]; exact backward hp' hd (by omega)⟩

/-- An unbounded sum would force arbitrarily heavy *common* sets of
nondivisors on arbitrarily long intervals beyond every fixed prime cutoff. -/
theorem unbounded_iff_common_blocks :
    (∀ C : ℝ, ∃ n : ℕ, C < sumInvPrimesNotDvdCentralBinom n) ↔
    ∀ (H : ℕ) (C : ℝ), ∃ a : ℕ, ∃ s : Finset ℕ,
      C < weight s ∧ (∀ p ∈ s, 4*H < p) ∧ ∀ i ≤ H, s ⊆ survivors (a+i) := by
  constructor
  · intro h H C
    obtain ⟨n,hn⟩ := h (weight (Icc 1 (4*H)) + 2*C)
    obtain ⟨a,s,_,hs,hi,he⟩ := persists n H
    exact ⟨a,s,by linarith,hs,hi⟩
  · intro h C
    obtain ⟨a,s,hs,_,hi⟩ := h 0 C
    exact ⟨a+0, by rw [f_eq]; exact hs.trans_le (weight_mono (hi 0 le_rfl))⟩

/-- Any uniform upper bound attained somewhere in each bounded-length
interval controls the original sum everywhere. -/
theorem bounded_of_syndetic {H : ℕ} {B : ℝ}
    (h : ∀ a : ℕ, ∃ i ≤ H, sumInvPrimesNotDvdCentralBinom (a+i) ≤ B) :
    ∀ n : ℕ, sumInvPrimesNotDvdCentralBinom n ≤ weight (Icc 1 (4*H)) + 2*B := by
  intro n
  obtain ⟨a,s,_,_,hi,he⟩ := persists n H
  obtain ⟨i,hle,hb⟩ := h a
  rw [f_eq] at hb
  have := (weight_mono (hi i hle)).trans hb
  linarith

/-! ## Exact comparison with the initial interval -/

private theorem missing_step {p n : ℕ} (hp : p.Prime) :
    (¬p ∣ n.centralBinom) ↔ n%p < (p+1)/2 ∧ ¬p ∣ (n/p).centralBinom := by
  rw [missing_iff hp, missing_iff hp]
  have dec (j : ℕ) : n%p + p*(n/p%p^j) = n%p^(j+1) := by
    have := Nat.mod_add_div (n % (p*p^j)) p
    rwa [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, ← pow_succ'] at this
  constructor
  · intro hn
    refine ⟨?_, fun j => ?_⟩
    · have h := hn 1
      rw [pow_one] at h
      omega
    · have h := hn (j+1)
      rw [← dec j, pow_succ'] at h
      apply Nat.lt_of_mul_lt_mul_left (a := p)
      rw [mul_left_comm]
      omega
  · rintro ⟨hd,h⟩ (_ | j)
    · simp [Nat.mod_one]
    rw [← dec j, pow_succ']
    have hh := Nat.mul_le_mul_left p (Nat.succ_le_of_lt (h j))
    rw [Nat.succ_eq_add_one, mul_add, mul_one, mul_left_comm] at hh
    omega

/-- Replace the lowest k digits from radix b by the same digits in radix p,
retaining the remaining quotient as the high part. -/
private def expand (b p : ℕ) : ℕ → ℕ → ℕ
  | 0, i => i
  | k+1, i => i%b + p * expand b p k (i/b)

private theorem expand_mono {b p : ℕ} (hb : 0 < b) (hbp : b ≤ p) (k : ℕ) :
    StrictMono (expand b p k) := by
  induction k with
  | zero => exact fun _ _ h => h
  | succ k ih =>
    intro i j h
    rw [expand, expand]
    rcases (Nat.div_le_div_right (c := b) h.le).eq_or_lt with he|hl
    · rw [he]
      have h' := Nat.mod_add_div i b
      rw [he] at h'
      have := Nat.mod_add_div j b
      omega
    · have h' := Nat.mul_le_mul_left p (Nat.succ_le_of_lt (ih hl))
      rw [Nat.succ_eq_add_one,mul_add,mul_one] at h'
      have := Nat.mod_lt i hb
      omega

private theorem expand_super {b p : ℕ} (hb : 0 < b) (hbp : b ≤ p) (k i j : ℕ) :
    expand b p k i + expand b p k j ≤ expand b p k (i+j) := by
  induction k generalizing i j with
  | zero => exact le_rfl
  | succ k ih =>
    rw [expand, expand, expand, Nat.add_mod, Nat.add_div hb]
    have h := Nat.mul_le_mul_left p (ih (i/b) (j/b))
    rw [mul_add] at h
    have hi := Nat.mod_lt i hb
    have hj := Nat.mod_lt j hb
    by_cases he : i%b+j%b < b
    · rw [ite_eq_right (by omega), add_zero, Nat.mod_eq_of_lt he]
      omega
    · have hm := Nat.mul_le_mul_left p (Nat.succ_le_of_lt
        (expand_mono hb hbp k (Nat.lt_succ_self (i/b+j/b))))
      rw [Nat.succ_eq_add_one, mul_add, mul_one] at hm
      rw [ite_eq_left (by omega), Nat.mod_eq_sub_mod (by omega : b ≤ i%b+j%b),
        Nat.mod_eq_of_lt (by omega : i%b+j%b-b < b)]
      simp only [Nat.succ_eq_add_one] at hm
      omega

private theorem expand_good {p : ℕ} (hp : p.Prime) (k i : ℕ) (hi : i < ((p+1)/2)^k) :
    ¬p ∣ (expand ((p+1)/2) p k i).centralBinom := by
  have hp2 := hp.two_le
  have hb : 0 < (p+1)/2 := by omega
  induction k generalizing i with
  | zero =>
    rw [pow_zero] at hi
    have e : i = 0 := by omega
    simp [expand, e, hp.ne_one]
  | succ k ih =>
    rw [expand, missing_step hp, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hp.pos]
    have hr := Nat.mod_lt i hb
    have he : i%((p+1)/2) < p := by omega
    rw [Nat.mod_eq_of_lt he, Nat.div_eq_of_lt he, zero_add]
    exact ⟨hr, ih _ ((Nat.div_lt_iff_lt_mul hb).mpr (by rwa [← pow_succ]))⟩

private theorem exists_expand {p : ℕ} (hp : p.Prime) (k n : ℕ) (h : n < p^k)
    (hn : ¬p ∣ n.centralBinom) :
    ∃ i < ((p+1)/2)^k, expand ((p+1)/2) p k i = n := by
  have hp2 := hp.two_le
  have hb : 0 < (p+1)/2 := by omega
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at h
    exact ⟨n, by simpa using h, rfl⟩
  | succ k ih =>
    obtain ⟨hr,hd⟩ := (missing_step hp).mp hn
    obtain ⟨i,hi,he⟩ := ih (n/p) ((Nat.div_lt_iff_lt_mul hp.pos).mpr (by rwa [← pow_succ])) hd
    refine ⟨n%p + (p+1)/2*i, ?_, ?_⟩
    · have hm := Nat.mul_le_mul_left ((p+1)/2) (Nat.succ_le_of_lt hi)
      rw [Nat.succ_eq_add_one, mul_add, mul_one] at hm
      rw [pow_succ']
      omega
    · rw [expand, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hb, Nat.mod_eq_of_lt hr,
        Nat.div_eq_of_lt hr, zero_add, he, Nat.mod_add_div]

/-- Among all intervals of a fixed length, the one starting at zero
maximizes the number of misses for each prime simultaneously. -/
theorem count_le_initial {p : ℕ} (hp : p.Prime) (X H : ℕ) :
    count p X H ≤ count p 0 H := by
  let k := Nat.log p (X+H) + 1
  let b := (p+1)/2
  have hp2 := hp.two_le
  have hmono := expand_mono (by unfold b; omega : 0 < b) (by unfold b; omega : b ≤ p) k
  let s := (range H).filter (fun i => ¬p ∣ (X+i).centralBinom)
  have he : ∀ i ∈ s, ∃ t < b^k, expand b p k t = X+i := by
    intro i hi
    obtain ⟨hm,hd⟩ := mem_filter.mp hi
    exact exists_expand hp k (X+i) (lt_trans (Nat.add_lt_add_left (mem_range.mp hm) X)
      (Nat.lt_pow_succ_log_self hp.one_lt (X+H))) hd
  choose! rank hr hg using he
  change #s ≤ _
  rcases s.eq_empty_or_nonempty with h|h
  · simp [h]
  let a := s.min' h
  have ha : a ∈ s := min'_mem s h
  have hle (i : ℕ) (hi : i ∈ s) : rank a ≤ rank i := by
    rw [← hmono.le_iff_le, hg a ha, hg i hi]
    exact Nat.add_le_add_left (min'_le _ _ hi) _
  apply card_le_card_of_injOn (fun i => expand b p k (rank i - rank a))
  · intro i hi
    have hu := expand_super (by unfold b; omega : 0 < b) (by unfold b; omega : b ≤ p)
      k (rank i - rank a) (rank a)
    rw [Nat.sub_add_cancel (hle i hi), hg a ha, hg i hi] at hu
    have hh := mem_range.mp (mem_filter.mp hi).1
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by dsimp only; omega), ?_⟩
    rw [zero_add]
    exact expand_good hp k _ (lt_of_le_of_lt (Nat.sub_le _ _) (hr i hi))
  · intro i hi j hj hij
    have heq := hmono.injective hij
    have ha' := hle i hi
    have hb' := hle j hj
    have hrank : rank i = rank j := by omega
    have hc := hg i hi
    rw [hrank, hg j hj] at hc
    omega

theorem mass_le_initial {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (X H : ℕ) :
    ∑ i ∈ range H, mass s (X+i) ≤ ∑ i ∈ range H, mass s i := by
  have h := sum_mass s 0 H
  simp only [zero_add] at h
  rw [sum_mass, h]
  apply sum_le_sum
  intro p hp
  exact div_le_div_of_nonneg_right (by exact_mod_cast count_le_initial (hs p hp) X H)
    (by positivity)

/-- Transfer to the actual sum. The cost of the varying endpoint at the
origin is at most one unit per prime. -/
theorem prefix_transfer (X H : ℕ) :
    ∑ i ∈ range H, weight ((survivors (X+i)).filter (· ≤ H)) ≤
      (∑ i ∈ range H, sumInvPrimesNotDvdCentralBinom i) +
        ((Icc 1 H).filter Nat.Prime).card := by
  let s := (Icc 1 H).filter Nat.Prime
  let cost := fun (i p : ℕ) => if i < p then (1 : ℝ) / p else 0
  have hs : ∀ p ∈ s, Nat.Prime p := fun p hp => (mem_filter.mp hp).2
  have hc : ∑ i ∈ range H, ∑ p ∈ s, cost i p ≤ (s.card : ℝ) := by
    rw [sum_comm]
    suffices ∑ p ∈ s, ∑ i ∈ range H, cost i p ≤ ∑ _p ∈ s, (1 : ℝ) by simpa
    apply sum_le_sum
    intro p hp
    have hl := (mem_Icc.mp (mem_filter.mp hp).1).2
    have he : (range H).filter (· < p) = range p := by
      ext i
      simp only [mem_filter, mem_range]
      omega
    unfold cost
    rw [← sum_filter, he, sum_const, card_range, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    exact (div_self (by exact_mod_cast (hs p hp).ne_zero : (p : ℝ) ≠ 0)).le
  calc
    _ ≤ ∑ i ∈ range H, mass s (X+i) := by
      apply sum_le_sum
      intro i _
      rw [mass_eq]
      apply weight_mono
      intro p hp
      obtain ⟨hm,hle⟩ := mem_filter.mp hp
      obtain ⟨hp',_,hd⟩ := mem_survivors.mp hm
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp'.pos,hle⟩,hp'⟩,hd⟩
    _ ≤ ∑ i ∈ range H, mass s i := mass_le_initial hs X H
    _ ≤ ∑ i ∈ range H, (sumInvPrimesNotDvdCentralBinom i + ∑ p ∈ s, cost i p) := by
      apply sum_le_sum
      intro i _
      rw [mass_eq, split_weight _ (fun p => p ≤ i), f_eq]
      apply add_le_add
      · apply weight_mono
        intro p hp
        obtain ⟨hm,hle⟩ := mem_filter.mp hp
        obtain ⟨hp',hd⟩ := mem_filter.mp hm
        exact mem_survivors.mpr ⟨hs p hp', hle,hd⟩
      · unfold cost
        rw [← sum_filter]
        apply weight_mono
        intro p hp
        obtain ⟨hm,hle⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨(mem_filter.mp hm).1, lt_of_not_ge hle⟩
    _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add le_rfl hc

example : sumInvPrimesNotDvdCentralBinom 0 = 0 := by
  rw [f_eq, show survivors 0 = ∅ by decide]
  simp [weight]

example : sumInvPrimesNotDvdCentralBinom 3 = 1/3 := by
  rw [f_eq, show survivors 3 = {3} by decide]
  norm_num [weight]

example : sumInvPrimesNotDvdCentralBinom 10 = 71/105 := by
  rw [f_eq, show survivors 10 = {3,5,7} by decide]
  norm_num [weight]

end Erdos377
