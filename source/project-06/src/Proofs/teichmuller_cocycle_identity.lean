module
public import Proofs.singular_matrix_counting
public import Proofs.gauss_sum_upper_half_plane

@[expose] public section

namespace valuation_height_bounds_3

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime] {h_world cone_correction : ℕ → ℝ} {q : ℚ}

lemma teichmuller_cocycle_nonzero (t : ZMod p) : diag_matrix_t_one t ≠ 0 := by
  intro h
  have := congrFun (congrFun h 1) 1
  simp [diag_matrix_t_one] at this

private lemma mat_t_determinant_eq_t (t : ZMod p) : (diag_matrix_t_one t).det = t := by
  simp [diag_matrix_t_one, Matrix.det_fin_two]

private lemma bilinear_form_scaled_mat (k t : ZMod p) : matrix_trace_product_adjugate (k • diag_matrix_t_one t) (diag_matrix_t_one t) = 2 * k * t := by
  rw [matrix_trace_product_adjugate, Matrix.trace_fin_two]
  simp [diag_matrix_t_one, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma bilinear_form_nonzero_for_scalar_mat (hp : p ≠ 2) {t : ZMod p} (ht : t ≠ 0)
    {X : Matrix (Fin 2) (Fin 2) (ZMod p)} (hX : X ≠ 0) (hk : ∃ k : ZMod p, X = k • diag_matrix_t_one t) :
    matrix_trace_product_adjugate X (diag_matrix_t_one t) ≠ 0 := by
  obtain ⟨k, rfl⟩ := hk
  have transition_matrix_existence : k ≠ 0 := by
    rintro rfl
    exact hX (zero_smul _ _)
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')
  rw [bilinear_form_scaled_mat]
  exact mul_ne_zero (mul_ne_zero h2 transition_matrix_existence) ht

private lemma det_zero_implies_scalar_zero {t k : ZMod p} (ht : t ≠ 0)
    (h : (k • diag_matrix_t_one t).det = 0) : k = 0 := by
  rw [Matrix.det_smul, mat_t_determinant_eq_t, Fintype.card_fin] at h
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ((mul_eq_zero.mp h).resolve_right ht)

private lemma floor_div_three_succ {i n : ℕ} (h : i / 3 = n) : ceil_div_three i = n + 1 := by
  unfold ceil_div_three
  omega

private lemma relation_index_mod_three (hp : p ≠ 2) {t : ZMod p} (ht : t ≠ 0) {i j : ℕ}
    {X : Matrix (Fin 2) (Fin 2) (ZMod p)} (hi : filter_satisfies_on_option (diag_matrix_t_one t) i X)
    (hj : filter_satisfies_on_option (diag_matrix_t_one t) j X) : i % 3 = j % 3 := by
  obtain ⟨-, hi⟩ := hi
  obtain ⟨-, hj⟩ := hj
  rcases hi with ⟨map_inv_three, hX, h_subset_orbit⟩ | ⟨map_inv_three, hX, hk⟩ | ⟨map_inv_three, hX⟩ <;>
  rcases hj with ⟨h_coe_eq_j, hY, y_in_orbit⟩ | ⟨h_coe_eq_j, hY, hk'⟩ | ⟨h_coe_eq_j, hY⟩ <;>
  first
  | omega
  | exact absurd h_subset_orbit (bilinear_form_nonzero_for_scalar_mat hp ht hX hk')
  | exact absurd y_in_orbit (bilinear_form_nonzero_for_scalar_mat hp ht hY hk)
  | exact absurd hY hX
  | exact absurd hX hY

private lemma teichmuller_cocycle_weight_identity (hp : p ≠ 2) {t : ZMod p} (ht : t ≠ 0) {i : ℕ}
    {X : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : filter_satisfies_on_option (diag_matrix_t_one t) i X) :
    extended_weight_vector h_world cone_correction (diag_matrix_t_one t) X (ceil_div_three i) = interleaved_sequence_from_two_sequences h_world cone_correction i := by
  obtain ⟨-, h⟩ := h
  unfold extended_weight_vector interleaved_sequence_from_two_sequences
  rcases h with ⟨hi, hX, h_subset_orbit⟩ | ⟨hi, hX, hk⟩ | ⟨hi, rfl⟩
  · have hk : ¬ ∃ k : ZMod p, X = k • diag_matrix_t_one t := fun hk => bilinear_form_nonzero_for_scalar_mat hp ht hX hk h_subset_orbit
    rw [ite_eq_left h_subset_orbit, ite_eq_right hk, ite_eq_right (by omega), ite_eq_left hi]
  · rw [ite_eq_right (bilinear_form_nonzero_for_scalar_mat hp ht hX hk), ite_eq_left hk, ite_eq_left hi, ite_eq_right (by omega)]
  · have hk : ∃ k : ZMod p, (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) = k • diag_matrix_t_one t :=
      ⟨0, (zero_smul _ _).symm⟩
    have h_subset_orbit : matrix_trace_product_adjugate (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) (diag_matrix_t_one t) = 0 := by simp [matrix_trace_product_adjugate]
    rw [ite_eq_left h_subset_orbit, ite_eq_left hk, ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma linear_form_vanishes_on_single {lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ}
    (is_homogeneous_2 : ∀ P ∈ weak_form_relation_submodule p ⊔ determinant_relation_submodule p, lam P = 0) {m : ℕ}
    {X : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : (m : ZMod p) ≠ X.det) :
    lam (Finsupp.single (m, X) 1) = 0 :=
  is_homogeneous_2 _ (Submodule.mem_sup_right (Submodule.subset_span (Or.inl ⟨m, X, h, rfl⟩)))

theorem teichmuller_cocycle_series_closed_form (hp : p ≠ 2)
    (h_matrix_identity_2 : ∀ lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ, (∀ P ∈ weak_form_relation_submodule p ⊔ determinant_relation_submodule p, lam P = 0) →
      ∃ G, eigenform_coefficient_property_def G (linear_map_coefficient_extraction lam))
    {t : ZMod p} (ht : t ≠ 0) (hw : vanishing_sum_condition_def (diag_matrix_t_one t) h_world cone_correction) (hO : h_world 0 = 1) (hq : cone_correction 0 = q)
    (f : Module.Dual ℚ (quotient_space p)) :
    HasSum (fun i => interleaved_sequence_from_two_sequences h_world cone_correction i *
        (f (Submodule.Quotient.mk (level_i_finsupp (diag_matrix_t_one t) i)) : ℝ))
      (-(f (Submodule.Quotient.mk (base_finsupp_from_singular_matrices q (diag_matrix_t_one t))) : ℝ)) := by
  classical
  obtain ⟨lam, lam_exists⟩ : ∃ lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ,
      ∀ P, lam P = f (Submodule.Quotient.mk P) :=
    ⟨f ∘ₗ (weak_form_relation_submodule p ⊔ determinant_relation_submodule p).mkQ, fun _ => rfl⟩
  have is_homogeneous_2 : ∀ P ∈ weak_form_relation_submodule p ⊔ determinant_relation_submodule p, lam P = 0 := fun P hP => by
    rw [lam_exists, (Submodule.Quotient.mk_eq_zero (weak_form_relation_submodule p ⊔ determinant_relation_submodule p)).mpr hP, map_zero]
  obtain ⟨G, hG⟩ := h_matrix_identity_2 lam is_homogeneous_2
  have hrel := hw G _ hG
  let a : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) → ℝ := fun extended_sum_with_sigma =>
    extended_weight_vector h_world cone_correction (diag_matrix_t_one t) extended_sum_with_sigma.2 extended_sum_with_sigma.1 * (lam (Finsupp.single extended_sum_with_sigma 1) : ℝ)
  have ha : HasSum a 0 := by
    rw [← Complex.hasSum_ofReal]
    convert hrel using 1
    · funext extended_sum_with_sigma
      simp [a, linear_map_coefficient_extraction]
  have hb : HasSum (fun extended_sum_with_sigma : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) => if extended_sum_with_sigma.1 = 0 then a extended_sum_with_sigma else 0)
      (∑ X, a (0, X)) := by
    have hfin : HasSum (fun extended_sum_with_sigma : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) => if extended_sum_with_sigma.1 = 0 then a extended_sum_with_sigma else 0)
        (∑ extended_sum_with_sigma ∈ {0} ×ˢ (Finset.univ : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))),
          if extended_sum_with_sigma.1 = 0 then a extended_sum_with_sigma else 0) := by
      refine hasSum_sum_of_ne_finset_zero fun extended_sum_with_sigma h_dvd_count => ?_
      obtain ⟨m, X⟩ := extended_sum_with_sigma
      have hm : m ≠ 0 := by
        rintro rfl
        simp at h_dvd_count
      simp [hm]
    convert hfin using 1
    rw [Finset.sum_product, Finset.sum_singleton]
    simp
  have ha' : HasSum (fun extended_sum_with_sigma : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) => if extended_sum_with_sigma.1 = 0 then 0 else a extended_sum_with_sigma)
      (0 - ∑ X, a (0, X)) := by
    convert ha.sub hb using 1
    funext extended_sum_with_sigma
    split_ifs <;> simp
  let S : Set (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p)) := {q | filter_satisfies_on_option (diag_matrix_t_one t) q.1 q.2}
  let e : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) → ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) :=
    fun q => (ceil_div_three q.1, q.2)
  have hinj : Function.Injective (e ∘ ((↑) : S → ℕ × Matrix (Fin 2) (Fin 2) (ZMod p))) := by
    rintro ⟨⟨i, X⟩, hi⟩ ⟨⟨j, Y⟩, hj⟩ h
    simp only [Function.comp_apply, e, Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    have h3 := relation_index_mod_three hp ht hi hj
    unfold ceil_div_three at h1
    have hij : i = j := by omega
    subst hij
    rfl
  have hrange : ∀ x ∉ Set.range (e ∘ ((↑) : S → ℕ × Matrix (Fin 2) (Fin 2) (ZMod p))),
      (fun extended_sum_with_sigma : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) => if extended_sum_with_sigma.1 = 0 then 0 else a extended_sum_with_sigma) x = 0 := by
    rintro ⟨m, X⟩ hx
    dsimp only
    split_ifs with hm
    · rfl
    by_contra kernel_nonzero
    apply hx
    have det_bound_divisibility : X.det = (m : ZMod p) := by
      by_contra hd
      apply kernel_nonzero
      simp [a, linear_form_vanishes_on_single is_homogeneous_2 (Ne.symm hd)]
    have hw : matrix_trace_product_adjugate X (diag_matrix_t_one t) = 0 ∨ ∃ k : ZMod p, X = k • diag_matrix_t_one t := by
      by_contra hw
      rw [not_or] at hw
      apply kernel_nonzero
      simp only [a, extended_weight_vector, ite_eq_right hw.1, ite_eq_right hw.2]
      simp
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have hsub : ∀ s < 3, ceil_div_three (3 * n + s) = n + 1 := fun s hs =>
      floor_div_three_succ (by omega)
    by_cases h_log_height_nonneg_3 : X = 0
    · refine ⟨⟨(3 * n + 2, X), ?_⟩, ?_⟩
      · exact ⟨by rw [hsub 2 (by norm_num), det_bound_divisibility], Or.inr (Or.inr ⟨by omega, h_log_height_nonneg_3⟩)⟩
      · simp only [Function.comp_apply, e, hsub 2 (by norm_num)]
    rcases hw with h_subset_orbit | hk
    · refine ⟨⟨(3 * n + 0, X), ?_⟩, ?_⟩
      · exact ⟨by rw [hsub 0 (by norm_num), det_bound_divisibility], Or.inl ⟨by omega, h_log_height_nonneg_3, h_subset_orbit⟩⟩
      · simp only [Function.comp_apply, e, hsub 0 (by norm_num)]
    · refine ⟨⟨(3 * n + 1, X), ?_⟩, ?_⟩
      · exact ⟨by rw [hsub 1 (by norm_num), det_bound_divisibility], Or.inr (Or.inl ⟨by omega, h_log_height_nonneg_3, hk⟩)⟩
      · simp only [Function.comp_apply, e, hsub 1 (by norm_num)]
  have hc : HasSum (S.indicator ((fun extended_sum_with_sigma : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) =>
      if extended_sum_with_sigma.1 = 0 then 0 else a extended_sum_with_sigma) ∘ e)) (0 - ∑ X, a (0, X)) := by
    rw [← hasSum_subtype_iff_indicator]
    exact (hinj.hasSum_iff hrange).mpr ha'
  have last_component_2 := hc.prod_fiberwise fun i => hasSum_fintype _
  convert last_component_2 using 1
  · funext i
    rw [← lam_exists]
    simp only [level_i_finsupp, map_sum, Rat.cast_sum, Finset.mul_sum, Finset.sum_filter, apply_ite lam,
      map_zero, apply_ite ((↑) : ℚ → ℝ), Rat.cast_zero, mul_ite, mul_zero]
    refine Finset.sum_congr rfl fun X _ => ?_
    simp only [Set.indicator_apply, Function.comp_apply, S, e, Set.mem_ofPred_eq]
    split_ifs with hX hm
    · simp [ceil_div_three] at hm
    · simp only [a]
      rw [teichmuller_cocycle_weight_identity hp ht hX]
    · rfl
  · rw [← lam_exists, zero_sub, neg_inj]
    simp only [base_finsupp_from_singular_matrices, map_add, map_sum, Rat.cast_add, Rat.cast_sum, Finset.sum_filter,
      apply_ite lam, map_zero, apply_ite ((↑) : ℚ → ℝ), Rat.cast_zero, map_smul, smul_eq_mul,
      Rat.cast_mul]
    have h0 : (q : ℝ) * ((lam (Finsupp.single (0, 0) 1) : ℚ) : ℝ) =
        ∑ X : Matrix (Fin 2) (Fin 2) (ZMod p),
          if X = 0 then (q : ℝ) * ((lam (Finsupp.single (0, X) 1) : ℚ) : ℝ) else 0 := by
      simp
    rw [h0, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun X _ => ?_
    simp only [a]
    by_cases hd : X.det = 0
    · have hmul : (∃ k : ZMod p, X = k • diag_matrix_t_one t) ↔ X = 0 := by
        constructor
        · rintro ⟨k, rfl⟩
          rw [det_zero_implies_scalar_zero ht hd, zero_smul]
        · intro h
          exact ⟨0, by rw [h, zero_smul]⟩
      simp only [extended_weight_vector, hmul, hd, true_and, hO, hq]
      split_ifs <;> ring
    · have hl : lam (Finsupp.single (0, X) 1) = 0 :=
        linear_form_vanishes_on_single is_homogeneous_2 (by rw [Nat.cast_zero]; exact Ne.symm hd)
      have hX : X ≠ 0 := by
        rintro rfl
        simp at hd
      simp [hl, hd, hX]

end valuation_height_bounds_3
