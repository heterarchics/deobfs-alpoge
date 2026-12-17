import Proofs.cone_system_height
import Proofs.place_height_cone_fundamentals

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open Polynomial NumberField

section Values
variable {E : Type} [Field E] [NumberField E] (v : FinitePlace E)

private def valuation_ring_subring_cone_fundamental_theory (K : Subfield E) : Subring E where
  carrier := {a | a ∈ K ∧ v a ≤ 1}
  mul_mem' ha hb := ⟨K.mul_mem ha.1 hb.1, by
    rw [map_mul]; exact (mul_le_mul ha.2 hb.2 (apply_nonneg v _) zero_le_one).trans (by simp)⟩
  one_mem' := ⟨K.one_mem, by simp⟩
  add_mem' ha hb := ⟨K.add_mem ha.1 hb.1, (FinitePlace.add_le v _ _).trans (max_le ha.2 hb.2)⟩
  zero_mem' := ⟨K.zero_mem, by simp⟩
  neg_mem' ha := ⟨K.neg_mem ha.1, by rw [map_neg_eq_map]; exact ha.2⟩

private lemma valuation_power_characterization_cone_fundamental_theory (ϖ : E) (h_varpi_ne_zero : ϖ ≠ 0) (sieve_nonzero_cond : ∀ x, v x < 1 → v x ≤ v ϖ) :
    ∀ (N : ℕ) (x : E), v ϖ ^ N < v x → v x < 1 → ∃ n : ℕ, v x = v ϖ ^ (n + 1) := by
  have hpos : 0 < v ϖ := FinitePlace.pos_iff.mpr h_varpi_ne_zero
  intro N
  induction N with
  | zero => intro x h1 h2; rw [pow_zero] at h1; linarith
  | succ N ih =>
    intro x hN hx
    rcases (sieve_nonzero_cond x hx).lt_or_eq with hlt | heq
    · have h1 : v (x / ϖ) < 1 := by rw [map_div₀, div_lt_one hpos]; exact hlt
      have h2 : v ϖ ^ N < v (x / ϖ) := by rw [map_div₀, lt_div_iff₀ hpos, ← pow_succ]; exact hN
      obtain ⟨n, hn⟩ := ih _ h2 h1
      refine ⟨n + 1, ?_⟩
      rw [map_div₀, div_eq_iff hpos.ne'] at hn
      rw [hn, ← pow_succ]
    · exact ⟨0, by rw [zero_add, pow_one]; exact heq⟩

private lemma exists_uniformizer_with_abs_norm_inv (ϖ : E) (h_varpi_ne_zero : ϖ ≠ 0) (hϖ : v ϖ < 1) (sieve_nonzero_cond : ∀ x, v x < 1 → v x ≤ v ϖ)
    (K : Subfield E) : ∃ π ∈ valuation_ring_subring_cone_fundamental_theory v K, v π < 1 ∧
      ∀ a ∈ valuation_ring_subring_cone_fundamental_theory v K, v a < 1 → ∃ b ∈ valuation_ring_subring_cone_fundamental_theory v K, a = π * b := by
  classical
  have hpos : ∀ x : E, x ≠ 0 → 0 < v x := fun x hx => FinitePlace.pos_iff.mpr hx
  by_cases posDef_trivial_identity : ∀ a ∈ K, a ≠ 0 → v a = 1
  · refine ⟨0, ⟨K.zero_mem, by simp⟩, by simp, fun a ha hva => ⟨0, ⟨K.zero_mem, by simp⟩, ?_⟩⟩
    by_contra kernel_nonzero
    have ha0 : a ≠ 0 := by intro h; apply kernel_nonzero; simp [h]
    exact absurd (posDef_trivial_identity a ha.1 ha0) hva.ne
  push Not at posDef_trivial_identity
  obtain ⟨a0, a0_spec, ha0, h_val_pos_2⟩ := posDef_trivial_identity
  have key : ∀ x : E, x ≠ 0 → v x < 1 → ∃ n : ℕ, v x = v ϖ ^ (n + 1) := by
    intro x hx hx1
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (hpos x hx) hϖ
    exact valuation_power_characterization_cone_fundamental_theory v ϖ h_varpi_ne_zero sieve_nonzero_cond N x hN hx1
  have hex : ∃ n : ℕ, ∃ a ∈ K, a ≠ 0 ∧ v a = v ϖ ^ (n + 1) := by
    rcases lt_or_gt_of_ne h_val_pos_2 with hlt | hgt
    · obtain ⟨n, hn⟩ := key a0 ha0 hlt
      exact ⟨n, a0, a0_spec, ha0, hn⟩
    · have hi : v a0⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
      obtain ⟨n, hn⟩ := key a0⁻¹ (inv_ne_zero ha0) hi
      exact ⟨n, a0⁻¹, K.inv_mem a0_spec, inv_ne_zero ha0, hn⟩
  obtain ⟨π, h_level, pi_ne_zero_2, h_val_lt_one⟩ := Nat.find_spec hex
  have v_positive := hpos ϖ h_varpi_ne_zero
  have h_level_bound_2 : v π < 1 := by rw [h_val_lt_one]; exact pow_lt_one₀ v_positive.le hϖ (Nat.succ_ne_zero _)
  refine ⟨π, ⟨h_level, h_level_bound_2.le⟩, h_level_bound_2, fun a ha hva => ?_⟩
  by_cases ha0 : a = 0
  · exact ⟨0, ⟨K.zero_mem, by simp⟩, by simp [ha0]⟩
  obtain ⟨m, hm⟩ := key a ha0 hva
  have hnm : Nat.find hex ≤ m := Nat.find_min' hex ⟨a, ha.1, ha0, hm⟩
  have hle : v a ≤ v π := by
    rw [hm, h_val_lt_one]; exact pow_le_pow_of_le_one v_positive.le hϖ.le (by omega)
  refine ⟨a / π, ⟨K.div_mem ha.1 h_level, ?_⟩, ?_⟩
  · rw [map_div₀, div_le_one (hpos π pi_ne_zero_2)]; exact hle
  · field_simp

private lemma valuation_sum_lt_bound {ι : Type} (s : Finset ι) (t : ι → E) {r : ℝ} (hr : 0 < r)
    (h : ∀ i ∈ s, v (t i) < r) : v (∑ i ∈ s, t i) < r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (FinitePlace.add_le v _ _).trans_lt (max_lt (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma root_valuation_le_one_cone_fundamental_theory (θ : E) (P : E[X]) (hP : P.Monic) (hc : ∀ i, v (P.coeff i) ≤ 1)
    (h0 : P.eval θ = 0) : v θ ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have homogeneous_form_eval_diophantine_approximation_main_2 : θ ^ P.natDegree = -∑ i ∈ Finset.range P.natDegree, P.coeff i * θ ^ i := by
    have h := h0
    rw [hP.as_sum] at h
    simp only [eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C] at h
    linear_combination h
  have hbound : v (∑ i ∈ Finset.range P.natDegree, P.coeff i * θ ^ i) < v θ ^ P.natDegree := by
    refine valuation_sum_lt_bound v _ _ (pow_pos (zero_lt_one.trans hgt) _) fun i hi => ?_
    rw [map_mul, map_pow]
    calc v (P.coeff i) * v θ ^ i ≤ 1 * v θ ^ i :=
          mul_le_mul_of_nonneg_right (hc i) (pow_nonneg (apply_nonneg v _) _)
      _ < v θ ^ P.natDegree := by
          rw [one_mul]; exact pow_lt_pow_right₀ hgt (Finset.mem_range.mp hi)
  have h := congrArg v homogeneous_form_eval_diophantine_approximation_main_2
  rw [map_neg_eq_map, map_pow] at h
  linarith

private lemma valuation_natCast_le_one (n : ℕ) : v (n : E) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (FinitePlace.add_le v _ _).trans (max_le ih (by simp))

private lemma finite_place_sum_lt_one (s : Finset ℕ) (t : ℕ → E) (h : ∀ i ∈ s, v (t i) < 1) : v (∑ i ∈ s, t i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact lt_of_le_of_lt (FinitePlace.add_le v _ _)
      (max_lt (h j (Finset.mem_insert_self j s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma valuation_sum_le_one_cone_fundamental_theory (s : Finset ℕ) (t : ℕ → E) (h : ∀ i ∈ s, v (t i) ≤ 1) : v (∑ i ∈ s, t i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (FinitePlace.add_le v _ _).trans
      (max_le (h j (Finset.mem_insert_self j s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma valuation_of_eval_in_subfield_cone (π : E) (K : Subfield E) (hπ : π ∈ valuation_ring_subring_cone_fundamental_theory v K) (h_level_bound_2 : v π < 1)
    (gauss_valuation_on_polynomials : ∀ a ∈ valuation_ring_subring_cone_fundamental_theory v K, v a < 1 → ∃ b ∈ valuation_ring_subring_cone_fundamental_theory v K, a = π * b) (θ : E) (hθ : v θ ≤ 1)
    (P : (valuation_ring_subring_cone_fundamental_theory v K)[X]) (hP : P.Monic) (h0 : P.eval₂ (valuation_ring_subring_cone_fundamental_theory v K).subtype θ = 0)
    (h1 : v ((derivative P).eval₂ (valuation_ring_subring_cone_fundamental_theory v K).subtype θ) = 1) (f : (valuation_ring_subring_cone_fundamental_theory v K)[X])
    (hf : f.eval₂ (valuation_ring_subring_cone_fundamental_theory v K).subtype θ ≠ 0) : ∃ a ∈ K, v (f.eval₂ (valuation_ring_subring_cone_fundamental_theory v K).subtype θ) = v a := by
  classical
  have hmem : ∀ a : (valuation_ring_subring_cone_fundamental_theory v K), (a : E) ∈ K ∧ v a ≤ 1 := fun a => a.2
  have bound_add_diophantine_approximation_bounds_7 : ∀ a b : E, v a < 1 → v b < 1 → v (a + b) < 1 := fun a b ha hb =>
    lt_of_le_of_lt (FinitePlace.add_le v _ _) (max_lt ha hb)
  have hsub : ∀ a b : E, v a < 1 → v b < 1 → v (a - b) < 1 := fun a b ha hb => by
    rw [sub_eq_add_neg]; exact bound_add_diophantine_approximation_bounds_7 a _ ha (by rwa [map_neg_eq_map])
  have hmul : ∀ a b : E, v a < 1 → v b ≤ 1 → v (a * b) < 1 := fun a b ha hb => by
    rw [map_mul]; exact (mul_le_mul_of_nonneg_left hb (apply_nonneg v a)).trans_lt (by rwa [mul_one])
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ f : (valuation_ring_subring_cone_fundamental_theory v K)[X], v (f.eval₂ (valuation_ring_subring_cone_fundamental_theory v K).subtype θ) ≤ 1 := by
    intro f
    rw [eval₂_eq_sum_range]
    refine valuation_sum_le_one_cone_fundamental_theory v _ _ fun i _ => ?_
    rw [map_mul, map_pow]
    exact (mul_le_mul (hmem _).2 (pow_le_one₀ (apply_nonneg v _) hθ) (by positivity) zero_le_one).trans
      (by simp)
  have h_j_bound_5 : ∀ f : (valuation_ring_subring_cone_fundamental_theory v K)[X], (∀ i, v (f.coeff i : E) < 1) → v (f.eval₂ (valuation_ring_subring_cone_fundamental_theory v K).subtype θ) < 1 := by
    intro f hf
    rw [eval₂_eq_sum_range]
    refine finite_place_sum_lt_one v _ _ fun i _ => ?_
    rw [map_mul, map_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (apply_nonneg v _) hθ) (apply_nonneg v _)).trans_lt
      (by rw [mul_one]; exact hf i)
  have hderiv : ∀ f : (valuation_ring_subring_cone_fundamental_theory v K)[X], (∀ i, v (f.coeff i : E) < 1) → ∀ i, v ((derivative f).coeff i : E) < 1 := by
    intro f hf i
    rw [coeff_derivative]
    push_cast
    exact hmul _ _ (hf _) (by exact_mod_cast valuation_natCast_le_one v (i + 1))
  have hdvd : ∀ s : (valuation_ring_subring_cone_fundamental_theory v K)[X], (∀ i, v (s.coeff i : E) < 1) → ∃ s₁ : (valuation_ring_subring_cone_fundamental_theory v K)[X], s = C ⟨π, hπ⟩ * s₁ := by
    intro s hs
    rw [← dvd_def, C_dvd_iff_dvd_coeff]
    intro i
    obtain ⟨b, hb, hab⟩ := gauss_valuation_on_polynomials _ (s.coeff i).2 (hs i)
    exact ⟨⟨b, hb⟩, Subtype.ext hab⟩
  have h_ratfunc_eval_pair : (C (⟨π, hπ⟩ : (valuation_ring_subring_cone_fundamental_theory v K))).eval₂ (valuation_ring_subring_cone_fundamental_theory v K).subtype θ = π := by rw [eval₂_C]; rfl
  have hex : ∃ n, ∃ g : (valuation_ring_subring_cone_fundamental_theory v K)[X], g.Monic ∧ g.natDegree = n ∧ v (g.eval₂ (valuation_ring_subring_cone_fundamental_theory v K).subtype θ) < 1 :=
    ⟨_, P, hP, rfl, by rw [h0, map_zero]; exact zero_lt_one⟩
  obtain ⟨g, hgm, hgd, coeff_eval_eq⟩ := Nat.find_spec hex
  have exists_orthogonal_nilpotent_element : ∀ q : (valuation_ring_subring_cone_fundamental_theory v K)[X], q.Monic → q.natDegree < Nat.find hex → ¬ v (q.eval₂ (valuation_ring_subring_cone_fundamental_theory v K).subtype θ) < 1 :=
    fun q hq hd frame_derivative_formula => Nat.find_min hex hd ⟨q, hq, rfl, frame_derivative_formula⟩
  have h_main_bound_4 : ∀ m, ∀ r : (valuation_ring_subring_cone_fundamental_theory v K)[X], r.natDegree = m → r.natDegree < Nat.find hex →
      v (r.eval₂ (valuation_ring_subring_cone_fundamental_theory v K).subtype θ) < 1 → ∀ i, v (r.coeff i : E) < 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro r hrm hrd hrv
    by_cases hr0 : r = 0
    · intro i; simp [hr0]
    have hlc : v (r.leadingCoeff : E) < 1 := by
      by_contra hlc
      have l_ne_one : v (r.leadingCoeff : E) = 1 := le_antisymm (hmem _).2 (not_lt.1 hlc)
      have h_last_bound : (r.leadingCoeff : E) ≠ 0 := fun h => by rw [h, map_zero] at l_ne_one; exact zero_ne_one l_ne_one
      have hinv : (r.leadingCoeff : E)⁻¹ ∈ (valuation_ring_subring_cone_fundamental_theory v K) := ⟨K.inv_mem (hmem _).1, by rw [map_inv₀, l_ne_one, inv_one]⟩
      have hu : (⟨_, hinv⟩ : (valuation_ring_subring_cone_fundamental_theory v K)) * r.leadingCoeff = 1 := Subtype.ext (inv_mul_cancel₀ h_last_bound)
      have hu0 : (⟨_, hinv⟩ : (valuation_ring_subring_cone_fundamental_theory v K)) ≠ 0 := fun h => by
        rw [h, zero_mul] at hu; exact zero_ne_one hu
      refine exists_orthogonal_nilpotent_element (C ⟨_, hinv⟩ * r) (monic_C_mul_of_mul_leadingCoeff_eq_one hu)
        (by rw [natDegree_C_mul hu0]; exact hrd) ?_
      rw [eval₂_mul, eval₂_C, map_mul]
      change v (r.leadingCoeff : E)⁻¹ * _ < 1
      rwa [map_inv₀, l_ne_one, inv_one, one_mul]
    have hlead : v ((C r.leadingCoeff * X ^ r.natDegree).eval₂ (valuation_ring_subring_cone_fundamental_theory v K).subtype θ) < 1 := by
      rw [eval₂_mul, eval₂_C, eval₂_X_pow]
      exact hmul _ _ hlc (by rw [map_pow]; exact pow_le_one₀ (apply_nonneg v _) hθ)
    have hE : ∀ i, v (r.eraseLead.coeff i : E) < 1 := by
      rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero r with hlt | he
      · refine ih _ (hrm ▸ hlt) r.eraseLead rfl (hlt.trans hrd) ?_
        have hsplit := eraseLead_add_C_mul_X_pow r
        have : r.eraseLead.eval₂ (valuation_ring_subring_cone_fundamental_theory v K).subtype θ = r.eval₂ (valuation_ring_subring_cone_fundamental_theory v K).subtype θ -
            (C r.leadingCoeff * X ^ r.natDegree).eval₂ (valuation_ring_subring_cone_fundamental_theory v K).subtype θ := by
          rw [eq_sub_iff_add_eq, ← eval₂_add, hsplit]
        rw [this]; exact hsub _ _ hrv hlead
      · intro i; simp [he]
    intro i
    by_cases hi : i = r.natDegree
    · rw [hi]; exact hlc
    · rw [← eraseLead_coeff_of_ne i hi]; exact hE i
  have hg1 : g ≠ 1 := by
    rintro rfl; rw [eval₂_one, map_one] at coeff_eval_eq; exact lt_irrefl _ coeff_eval_eq
  have lin_diff_eq : ∀ f : (valuation_ring_subring_cone_fundamental_theory v K)[X], v (f.eval₂ (valuation_ring_subring_cone_fundamental_theory v K).subtype θ) < 1 → ∀ i, v ((f %ₘ g).coeff i : E) < 1 := by
    intro f hf
    refine h_main_bound_4 _ _ rfl (hgd ▸ natDegree_modByMonic_lt f hgm hg1) ?_
    have : (f %ₘ g).eval₂ (valuation_ring_subring_cone_fundamental_theory v K).subtype θ = f.eval₂ (valuation_ring_subring_cone_fundamental_theory v K).subtype θ -
        g.eval₂ (valuation_ring_subring_cone_fundamental_theory v K).subtype θ * (f /ₘ g).eval₂ (valuation_ring_subring_cone_fundamental_theory v K).subtype θ := by
      rw [eq_sub_iff_add_eq, ← eval₂_mul, ← eval₂_add, modByMonic_add_div]
    rw [this]; exact hsub _ _ hf (hmul _ _ coeff_eval_eq (homogeneous_form_eval_diophantine_approximation_main_2 _))
  have h_splits := modByMonic_add_div P g
  have hρ := lin_diff_eq P (by rw [h0, map_zero]; exact zero_lt_one)
  have hh : v ((P /ₘ g).eval₂ (valuation_ring_subring_cone_fundamental_theory v K).subtype θ) = 1 := by
    refine le_antisymm (homogeneous_form_eval_diophantine_approximation_main_2 _) (not_lt.1 fun hlt => ?_)
    have h_placeholder := modByMonic_add_div (P /ₘ g) g
    have h_pow_bound_4 := lin_diff_eq _ hlt
    have h_valuation_bound_8 : v ((derivative P).eval₂ (valuation_ring_subring_cone_fundamental_theory v K).subtype θ) < 1 := by
      rw [← h_splits, ← h_placeholder, derivative_add, derivative_mul]
      simp only [eval₂_add, eval₂_mul]
      refine bound_add_diophantine_approximation_bounds_7 _ _ (h_j_bound_5 _ (hderiv _ hρ)) (bound_add_diophantine_approximation_bounds_7 _ _ ?_ (hmul _ _ coeff_eval_eq (homogeneous_form_eval_diophantine_approximation_main_2 _)))
      rw [mul_comm]
      exact hmul _ _ (bound_add_diophantine_approximation_bounds_7 _ _ (h_j_bound_5 _ h_pow_bound_4) (hmul _ _ coeff_eval_eq (homogeneous_form_eval_diophantine_approximation_main_2 _))) (homogeneous_form_eval_diophantine_approximation_main_2 _)
    rw [h1] at h_valuation_bound_8
    exact lt_irrefl _ h_valuation_bound_8
  have hdesc : ∀ f : (valuation_ring_subring_cone_fundamental_theory v K)[X], v (f.eval₂ (valuation_ring_subring_cone_fundamental_theory v K).subtype θ) < 1 →
      ∃ f₂ : (valuation_ring_subring_cone_fundamental_theory v K)[X], f.eval₂ (valuation_ring_subring_cone_fundamental_theory v K).subtype θ * (P /ₘ g).eval₂ (valuation_ring_subring_cone_fundamental_theory v K).subtype θ = π * f₂.eval₂ (valuation_ring_subring_cone_fundamental_theory v K).subtype θ := by
    intro f hf
    obtain ⟨r₁, hr₁⟩ := hdvd _ (lin_diff_eq f hf)
    obtain ⟨ρ₁, h_psi_prop_5⟩ := hdvd _ hρ
    refine ⟨r₁ * (P /ₘ g) - (f /ₘ g) * ρ₁, ?_⟩
    have hf' := congrArg (fun q => q.eval₂ (valuation_ring_subring_cone_fundamental_theory v K).subtype θ) (modByMonic_add_div f g)
    have hP' := congrArg (fun q => q.eval₂ (valuation_ring_subring_cone_fundamental_theory v K).subtype θ) h_splits
    have hr := congrArg (fun q => q.eval₂ (valuation_ring_subring_cone_fundamental_theory v K).subtype θ) hr₁
    have h_factorization_4 := congrArg (fun q => q.eval₂ (valuation_ring_subring_cone_fundamental_theory v K).subtype θ) h_psi_prop_5
    simp only [eval₂_add, eval₂_mul, eval₂_sub, h_ratfunc_eval_pair] at hf' hP' hr h_factorization_4 ⊢
    rw [h0] at hP'
    linear_combination (-(P /ₘ g).eval₂ (valuation_ring_subring_cone_fundamental_theory v K).subtype θ) * hf' + ((f /ₘ g).eval₂ (valuation_ring_subring_cone_fundamental_theory v K).subtype θ) * hP' +
      ((P /ₘ g).eval₂ (valuation_ring_subring_cone_fundamental_theory v K).subtype θ) * hr - ((f /ₘ g).eval₂ (valuation_ring_subring_cone_fundamental_theory v K).subtype θ) * h_factorization_4
  have hind : ∀ k : ℕ, ∀ f : (valuation_ring_subring_cone_fundamental_theory v K)[X], f.eval₂ (valuation_ring_subring_cone_fundamental_theory v K).subtype θ ≠ 0 → v π ^ k < v (f.eval₂ (valuation_ring_subring_cone_fundamental_theory v K).subtype θ) →
      ∃ a ∈ K, v (f.eval₂ (valuation_ring_subring_cone_fundamental_theory v K).subtype θ) = v a := by
    intro k
    induction k with
    | zero =>
      intro f _ hk
      rw [pow_zero] at hk
      exact absurd (homogeneous_form_eval_diophantine_approximation_main_2 f) (not_le.2 hk)
    | succ k ih =>
      intro f hf hk
      rcases (homogeneous_form_eval_diophantine_approximation_main_2 f).lt_or_eq with hlt | heq
      · obtain ⟨f₂, hf₂⟩ := hdesc f hlt
        have hvf := congrArg v hf₂
        rw [map_mul, map_mul, hh, mul_one] at hvf
        have hpos : 0 < v π * v (f₂.eval₂ (valuation_ring_subring_cone_fundamental_theory v K).subtype θ) := hvf ▸ FinitePlace.pos_iff.2 hf
        have pi_ne_zero_2 : 0 < v π := lt_of_le_of_ne (apply_nonneg v _) fun h => by
          rw [← h, zero_mul] at hpos; exact lt_irrefl _ hpos
        have h2 : 0 < v (f₂.eval₂ (valuation_ring_subring_cone_fundamental_theory v K).subtype θ) := lt_of_le_of_ne (apply_nonneg v _) fun h => by
          rw [← h, mul_zero] at hpos; exact lt_irrefl _ hpos
        rw [hvf, pow_succ'] at hk
        obtain ⟨a, ha, hva⟩ := ih f₂ (FinitePlace.pos_iff.1 h2) (lt_of_mul_lt_mul_left hk pi_ne_zero_2.le)
        exact ⟨π * a, K.mul_mem (hmem ⟨π, hπ⟩).1 ha, by rw [hvf, hva, map_mul]⟩
      · exact ⟨1, K.one_mem, by rw [heq, map_one]⟩
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (FinitePlace.pos_iff.2 hf) h_level_bound_2
  exact hind k f hf hk

private lemma unique_threshold_index (K : Subfield E) (c : ℕ → E) (hc : ∀ i, c i ∈ K) (s : Finset ℕ) :
    ∃ b ∈ K, b ≠ 0 ∧ ∀ i ∈ s, v (b * c i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, K.one_mem, one_ne_zero, by simp⟩
  | insert j s hj ih =>
    obtain ⟨b, h_derivative_bound_5, corollary_Q, hb⟩ := ih
    by_cases hj1 : v (b * c j) ≤ 1
    · refine ⟨b, h_derivative_bound_5, corollary_Q, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact hj1
      · exact hb i hi
    · push Not at hj1
      have hpos : 0 < v (b * c j) := one_pos.trans hj1
      have kernel_nonzero : b * c j ≠ 0 := FinitePlace.pos_iff.1 hpos
      refine ⟨b * (b * c j)⁻¹, K.mul_mem h_derivative_bound_5 (K.inv_mem (K.mul_mem h_derivative_bound_5 (hc j))),
        mul_ne_zero corollary_Q (inv_ne_zero kernel_nonzero), fun i hi => ?_⟩
      have key : v (b * (b * c j)⁻¹ * c i) = v (b * c i) / v (b * c j) := by
        rw [mul_right_comm, map_mul, map_inv₀, div_eq_mul_inv]
      rw [key, div_le_one hpos]
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact le_rfl
      · exact (hb i hi).trans hj1.le

private lemma valuation_of_eval_in_subfield (hR : iterative_approximation_estimates) (K : Subfield E) (θ : E) (P : E[X]) (hP : P.Monic)
    (hc : ∀ i, P.coeff i ∈ K ∧ v (P.coeff i) ≤ 1) (h0 : P.eval θ = 0) (h1 : v (P.derivative.eval θ) = 1)
    (f : E[X]) (hf : ∀ i, f.coeff i ∈ K) (kernel_nonzero : f.eval θ ≠ 0) : ∃ a ∈ K, v (f.eval θ) = v a := by
  obtain ⟨ϖ, h_varpi_ne_zero, hϖ, -, sieve_nonzero_cond⟩ := (hR E v).1
  obtain ⟨π, hπ, h_level_bound_2, gauss_valuation_on_polynomials⟩ := exists_uniformizer_with_abs_norm_inv v ϖ h_varpi_ne_zero hϖ sieve_nonzero_cond K
  have hθ : v θ ≤ 1 := root_valuation_le_one_cone_fundamental_theory v θ P hP (fun i => (hc i).2) h0
  obtain ⟨b, h_derivative_bound_5, corollary_Q, hb⟩ := unique_threshold_index v K f.coeff hf f.support
  have hb' : ∀ i, v (b * f.coeff i) ≤ 1 := by
    intro i
    by_cases hi : i ∈ f.support
    · exact hb i hi
    · rw [notMem_support_iff.1 hi]; simp
  have diophantine_approximation_height_bound_3 : C b * f ∈ lifts (valuation_ring_subring_cone_fundamental_theory v K).subtype := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_C_mul]
    exact ⟨⟨b * f.coeff n, K.mul_mem h_derivative_bound_5 (hf n), hb' n⟩, rfl⟩
  obtain ⟨pair_zero_eq_encode_decode_state, rational_in_zmultiples_implies_zero⟩ := (mem_lifts _).1 diophantine_approximation_height_bound_3
  have h_root_subfield : P ∈ lifts (valuation_ring_subring_cone_fundamental_theory v K).subtype := by
    rw [lifts_iff_coeff_lifts]
    exact fun n => ⟨⟨P.coeff n, hc n⟩, rfl⟩
  obtain ⟨P0, hP0, -, monic_degree_eq⟩ := lifts_and_natDegree_eq_and_monic h_root_subfield hP
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ g : (valuation_ring_subring_cone_fundamental_theory v K)[X],
      g.eval₂ (valuation_ring_subring_cone_fundamental_theory v K).subtype θ = (g.map (valuation_ring_subring_cone_fundamental_theory v K).subtype).eval θ :=
    fun g => (eval_map _ _).symm
  have eval_eq_bf : pair_zero_eq_encode_decode_state.eval₂ (valuation_ring_subring_cone_fundamental_theory v K).subtype θ = b * f.eval θ := by
    rw [homogeneous_form_eval_diophantine_approximation_main_2, rational_in_zmultiples_implies_zero, eval_mul, eval_C]
  obtain ⟨a, haK, ha⟩ := valuation_of_eval_in_subfield_cone v π K hπ h_level_bound_2 gauss_valuation_on_polynomials θ hθ P0 monic_degree_eq
    (by rw [homogeneous_form_eval_diophantine_approximation_main_2, hP0, h0]) (by rw [homogeneous_form_eval_diophantine_approximation_main_2, ← derivative_map, hP0, h1])
    pair_zero_eq_encode_decode_state (by rw [eval_eq_bf]; exact mul_ne_zero corollary_Q kernel_nonzero)
  refine ⟨a / b, K.div_mem haK h_derivative_bound_5, ?_⟩
  rw [eval_eq_bf, map_mul] at ha
  have hvb : 0 < v b := FinitePlace.pos_iff.2 corollary_Q
  rw [map_div₀, ← ha, mul_div_cancel_left₀ _ hvb.ne']

end Values

theorem cone_nonarchimedean_hensel_lift : nonarchimedean_place_implies_hensel_lift := by
  intro hR F E _ _ _ _ v T θ P hT hP hc h0 h1
  set K := IntermediateField.adjoin F T with hK
  have hint : IsIntegral K θ := by
    have hl : P ∈ lifts (algebraMap K E) := by
      rw [lifts_iff_coeff_lifts]
      exact fun n => ⟨⟨P.coeff n, (hc n).1⟩, rfl⟩
    obtain ⟨Q, hQ, -, h_witness_exists_3⟩ := lifts_and_natDegree_eq_and_monic hl hP
    exact ⟨Q, h_witness_exists_3, by rw [eval₂_eq_eval_map, hQ, h0]⟩
  have hle : IntermediateField.adjoin F (insert θ T) ≤
      (IntermediateField.adjoin K {θ}).restrictScalars F := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (rfl | hx)
    · exact IntermediateField.mem_adjoin_simple_self K x
    · exact (IntermediateField.adjoin K {θ}).algebraMap_mem ⟨x, IntermediateField.subset_adjoin F T hx⟩
  intro y hy
  have hy' : y ∈ (IntermediateField.adjoin K {θ}).toSubalgebra := hle hy
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hy'
  obtain ⟨g, rfl⟩ := hy'
  by_cases hg : aeval θ g = 0
  · exact ⟨0, by simp [hg]⟩
  have hgm : (aeval θ g) = (g.map (algebraMap K E)).eval θ := by rw [aeval_def, eval_map]
  change ∃ b, v (aeval θ g) = _
  rw [hgm] at hg ⊢
  obtain ⟨a, ha, hva⟩ := valuation_of_eval_in_subfield v hR K.toSubfield θ P hP hc h0 h1 _
    (fun i => by rw [coeff_map]; exact (g.coeff i).2) hg
  obtain ⟨b, hb⟩ := hT a ha
  exact ⟨b, hva.trans hb⟩

end bounded_height_framework.height_bound_conjectures_2.Cone
