module
public import Proofs.witt_vector_frobenius_4

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem.bounded_poly_construction_existence
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.Core bounded_height_framework.height_bound_implications.shift_invariance_bounds witt_frobenius_coefficient_filter

variable {α β σ φ : Type} {κ : ℕ}

def sum_map_inl_x (β σ : Type) (κ : ℕ) (a : α) : bounded_nilpotent_factorization_data α β σ κ := .inl (.inl a)
def mk_indexed_function (j : Fin 3) : bounded_nilpotent_factorization_data α β σ κ := .inr (.inl j)
def scale_param (b : homogeneous_exponent_type σ κ) : bounded_nilpotent_factorization_data α β σ κ := .inr (.inr (.inl b))
def level_weight (b i : homogeneous_exponent_type σ κ) : bounded_nilpotent_factorization_data α β σ κ := .inr (.inr (.inr (.inl (b, i))))
def embed_main_element (b i : homogeneous_exponent_type σ κ) : bounded_nilpotent_factorization_data α β σ κ := .inr (.inr (.inr (.inr (b, i))))

def define_elimination_polynomial (κ : ℕ) (den : MvPolynomial α ℤ) (num : β → MvPolynomial α ℤ) (e : σ → α) (E : ℕ) :
    numerator_index_type_filtered_submodule_main_theorem β σ κ → MvPolynomial (bounded_nilpotent_factorization_data α β σ κ) ℤ
  | .inl w => rename (sum_map_inl_x β σ κ) den * X (.inl (.inr w)) - rename (sum_map_inl_x β σ κ) (num w)
  | .inr (.inl j) => if j = 0 then X (mk_indexed_function 0) - rename (sum_map_inl_x β σ κ) den else X (mk_indexed_function 2) - (1 + X (mk_indexed_function 1) * X (mk_indexed_function 0) ^ E)
  | .inr (.inr (b, i)) => X (embed_main_element b i) - (X (scale_param b) * rename (sum_map_inl_x β σ κ ∘ e) (monomial i.1 1) + X (mk_indexed_function 2) * X (level_weight b i))

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def witt_map_polynomial (p : ℕ) [Fact p.Prime] (n : ℕ) (ι : Type) : MvPolynomial ι ℤ →+* witt_mv_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n ι :=
  (map_stab p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).toRingHom.comp (MvPolynomial.map (Int.castRingHom _))

theorem witt_map_polynomial_unfold {ι : Type} (F : MvPolynomial ι ℤ) :
    witt_map_polynomial p n ι F = map_stab p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (MvPolynomial.map (Int.castRingHom _) F) := rfl

theorem witt_map_polynomial_on_variable {ι : Type} (l : ι) : witt_map_polynomial p n ι (X l) = witt_vector_coefficient_power p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n l := by
  rw [witt_map_polynomial_unfold, map_X, map_stab, aeval_X, witt_vector_coefficient_power]

theorem witt_map_polynomial_as_aeval {ι : Type} (F : MvPolynomial ι ℤ) : witt_map_polynomial p n ι F = aeval (witt_vector_coefficient_power p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n) F := by
  have : witt_map_polynomial p n ι = (aeval (witt_vector_coefficient_power p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n) : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom :=
    ringHom_ext (fun r => by simp) fun l => by simp [witt_map_polynomial_on_variable]
  exact DFunLike.congr_fun this F

theorem norm_monotone_in_radius_bounded_poly_construction_existence {ι : Type} {K : Type} [Field K] {ω : ι → ℝ} {x y : ℝ} (h : x ≤ y) :
    weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K ω x ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K ω y := fun _ hA => mem_filter_mono hA h

theorem filtration_monotone_in_level_bounded_poly_construction_existence {ι κ' : Type} {K : Type} [Field K] {k k' : ℕ} (h : k ≤ k') (r : tree_truncation_data p κ' (witt_mv_polynomial K n ι)) :
    evaluation_submodule_bounded_height_framework p K n k r ≤ evaluation_submodule_bounded_height_framework p K n k' r := Submodule.map_mono (inf_le_inf_left _ (norm_monotone_in_radius_bounded_poly_construction_existence (Nat.cast_le.2 h)))

theorem norm_scaling_bound {ι : Type} {K : Type} [Field K] {τ : ι → ℝ} {t₀ c : ℝ} {A : witt_mv_polynomial K n ι} (h₀ : 0 ≤ t₀) (hτ : ∀ l, τ l ≤ t₀)
    (h : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c) : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (t₀ * c) := by
  refine mem_closed_sublevel_iff.2 fun a ha => (weighted_sum_monotone_in_weights hτ a).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 h a ha) h₀)
  simp only [dual_vector_sum_formula, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, Pi.one_apply]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem homogeneous_polynomial_decomposition_bounded_poly_construction_existence [Fintype (homogeneous_exponent_type σ κ)] {K : Type} [CommRing K] {h : MvPolynomial σ K} (hh : h.IsHomogeneous κ) :
    h = ∑ i : homogeneous_exponent_type σ κ, h.coeff i.1 • monomial i.1 (1 : K) := by
  classical
  ext a
  simp only [coeff_sum, coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases ha : a.degree = κ
  · rw [Finset.sum_eq_single ⟨a, ha⟩ (fun i _ hi => if_neg fun e => hi (Subtype.ext e)) (by simp), if_pos rfl]
  · rw [hh.coeff_eq_zero ha]
    exact (Finset.sum_eq_zero fun i _ => if_neg fun e : i.1 = a => ha (e ▸ i.2)).symm

theorem witt_vector_truncate_congruence {S : Type} [CommRing S] {x y : WittVector p S}
    (h : WittVector.truncate n x = WittVector.truncate n y) : witt_vector_truncation_agreement_core_diophantine_approximation n x y := fun j hj => by
  simpa only [WittVector.coeff_truncate] using congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h

theorem witt_map_rename_den (hB : frobenius_coefficient_properties) [Fintype α] [Fintype β] (hn : 0 < n) (den : MvPolynomial α ℤ) :
    witt_denominator_power p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (β := β) (up p den) = witt_map_polynomial p n _ (rename .inl den) := by
  rw [witt_map_polynomial_unfold, (hB p _ _ n hn).1, witt_denominator_power, witt_map_up_eq_aeval, aeval_rename]
  rfl

theorem main_existence_theorem_bounded_poly_construction_existence (hT : derivation_height_bounds) (h3 : null_membership_proposition) (hB : frobenius_coefficient_properties) [Fintype α] [Fintype β] [Fintype (homogeneous_exponent_type σ κ)]
    (hn : 0 < n) {k a t E k' W_c1_eq_M1_c : ℕ} (hk : 0 < k) {den : MvPolynomial α ℤ} {num : β → MvPolynomial α ℤ} {e : σ → α}
    {u : φ → α} (hden : den.totalDegree ≤ k) {P : witt_mv_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (α ⊕ β)}
    {𝒳 : Submodule (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (witt_mv_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (α ⊕ β))}
    (out : submodule_condition_witt_vector_polynomial_idioms p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (up p den) (fun l => up p (num l)) e u a t κ E k' P 𝒳)
    {τ : bounded_nilpotent_factorization_data α β σ κ → ℝ} {γ₀ : ℝ} {γ : ℕ → ℝ} (hτ : ∀ l, 0 ≤ τ (.inl l) ∧ τ (.inl l) ≤ k) (bdd_above_cond : 0 ≤ γ₀)
    (hP : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (τ ∘ .inl) γ₀) (g_at_base : γ 0 = k * k') (g1 : γ 1 = a * γ₀ + k * t) (g2 : 0 ≤ γ 2)
    (hy : ∀ b i, τ (embed_main_element b i) ≤ γ 2) (h_det_ne_zero_4 : 2 * (k' + k * E + κ + 1) + 2 ≤ W_c1_eq_M1_c) :
    ∃ h : MvPolynomial σ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), h ≠ 0 ∧ h.IsHomogeneous κ ∧ ∀ b,
      ∑ i : homogeneous_exponent_type σ κ, h.coeff i.1 • witt_map_polynomial p n _ (X (embed_main_element b i)) ∈
        null p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n W_c1_eq_M1_c (fun i => aeval (teichm_ller_lift p (fun _ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (define_elimination_polynomial κ den num e E i)) τ γ
          (option_eval_helper (witt_map_polynomial p n _ (X (mk_indexed_function 2))) fun f => witt_map_polynomial p n _ (X (sum_map_inl_x β σ κ (u f))) ^ a) 3 := by
  obtain ⟨-, -, -, h_iterated_exp_prop, -⟩ := hT p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n
  obtain ⟨pd, -, -, pb, sum_of_coefficients⟩ := h_iterated_exp_prop (Sum.inl : α ⊕ β → bounded_nilpotent_factorization_data α β σ κ) Sum.inl_injective
  obtain ⟨exponential_size_bound, product_le_exponential, card_le_two_pow_threshold, -⟩ := hB p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (bounded_nilpotent_factorization_data α β σ κ) n hn
  obtain ⟨h, h0, hh, htop⟩ := out.top
  set π := pull p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Sum.inl : α ⊕ β → bounded_nilpotent_factorization_data α β σ κ) with hπ
  set r : tree_truncation_data p (numerator_index_type_filtered_submodule_main_theorem β σ κ) (witt_mv_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (bounded_nilpotent_factorization_data α β σ κ)) :=
    fun i => aeval (teichm_ller_lift p (fun _ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (define_elimination_polynomial κ den num e E i) with hr
  set khatri_rao_transpose := k' + k * E + κ + 1 with h_length_bound_3
  have ceil_t_pow : (k' : ℝ) ≤ khatri_rao_transpose := Nat.cast_le.2 (by omega)
  have h_witt_in_submodule : ∀ i, witt_map_polynomial p n _ (define_elimination_polynomial κ den num e E i) ∈ evaluation_submodule_bounded_height_framework p _ n khatri_rao_transpose r := fun i => by
    rw [witt_map_polynomial_unfold, exponential_size_bound]
    exact product_le_exponential _ r khatri_rao_transpose i (by omega)
  have h_pi_witt_rename : ∀ F, π (witt_map_polynomial p n _ F) = witt_map_polynomial p n _ (rename .inl F) := fun F => by
    rw [witt_map_polynomial_unfold, pb, witt_map_polynomial_unfold, map_rename]
  have witt_denominator_eq : π (witt_denominator_power p _ n (up p den)) = witt_map_polynomial p n _ (rename (sum_map_inl_x β σ κ) den) := by
    rw [witt_map_rename_den hB hn, h_pi_witt_rename, rename_rename]
    rfl
  have h_eval_equivariant : ∀ l, π (localized_power p _ n l) = witt_map_polynomial p n _ (X (sum_map_inl_x β σ κ l)) := fun l => by
    have : localized_power p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (β := β) l = witt_map_polynomial p n _ (X (.inl l)) := (witt_map_polynomial_on_variable _).symm
    rw [this, h_pi_witt_rename, rename_X]
    rfl
  have mem_filtration_image : ∀ {A}, A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k' → π A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 khatri_rao_transpose := fun hA => mem_filter_mono (pd 1 _ _ hA) ceil_t_pow
  have h_map_submodule_le : (evaluation_submodule_bounded_height_framework p _ n k' (rel p _ n (up p den) fun l => up p (num l))).map π.toLinearMap ≤ evaluation_submodule_bounded_height_framework p _ n khatri_rao_transpose r := by
    refine (sum_of_coefficients Sum.inl _ r k' Sum.inl_injective fun w => ?_).trans (filtration_monotone_in_level_bounded_poly_construction_existence (by omega) r)
    refine witt_vector_truncate_congruence ?_
    have tr : ∀ l, WittVector.truncate n (WittVector.map π.toRingHom (teichm_ller_lift p (fun _ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l)) =
        WittVector.truncate n (teichm_ller_lift p (fun _ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inl l : bounded_nilpotent_factorization_data α β σ κ)) := fun l =>
      truncate_map_ev_teichmuller (dep := fun _ => n) (fun s => teichm_ller_lift p (fun _ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inl s : bounded_nilpotent_factorization_data α β σ κ)) l
    simp only [hr, rel, define_elimination_polynomial, witt_map_up_eq_aeval, map_sub, map_mul, aeval_X, aeval_rename, aeval_ring_homomorphism_commute, tr]
    rfl
  have h_weight_ideal : ∀ {N : Submodule (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _} {N' : Submodule (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _} {A}, A ∈ N * weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k' → N.map π.toLinearMap ≤ N' → π A ∈ N' * weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 khatri_rao_transpose := by
    intro N N' A hA hN
    have := Submodule.mem_map_of_mem (f := π.toLinearMap) hA
    rw [Submodule.map_mul] at this
    refine mul_le_mul' hN ?_ this
    rintro _ ⟨x, hx, rfl⟩
    exact mem_filtration_image hx
  have witt_poly_in_ideal : ∀ l, witt_map_polynomial p n (bounded_nilpotent_factorization_data α β σ κ) (X l) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 1 := fun l => witt_map_polynomial_on_variable (p := p) (n := n) l ▸ frobenius_poly_in_filter hn l
  have ceiling_quotient_formula : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have witt_in_weight_sub : witt_map_polynomial p n _ (rename (sum_map_inl_x β σ κ) den) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k := by
    rw [witt_map_polynomial_as_aeval]
    exact aeval_frobenius_in_filter hn ((totalDegree_rename_le _ _).trans hden)
  have scaled_eval_bound : π (map_stab p _ _ (rename (fun s => Sum.inl (e s)) h)) =
      ∑ i : homogeneous_exponent_type σ κ, h.coeff i.1 • witt_map_polynomial p n _ (rename (sum_map_inl_x β σ κ ∘ e) (monomial i.1 1)) := by
    rw [pb, rename_rename]
    conv_lhs => rw [homogeneous_polynomial_decomposition_bounded_poly_construction_existence hh]
    simp only [map_sum, map_smul, witt_map_polynomial_unfold, map_rename, map_monomial, map_one]
    rfl
  refine ⟨h, h0, hh, fun b => h3 p _ _ _ φ n khatri_rao_transpose W_c1_eq_M1_c r τ γ _ (witt_map_polynomial p n _ (X (mk_indexed_function 1)))
    (witt_map_polynomial p n _ (rename (sum_map_inl_x β σ κ) den) ^ E) (π (map_stab p _ _ (rename (fun s => Sum.inl (e s)) h)))
    (witt_map_polynomial p n _ (X (scale_param b))) (∑ i : homogeneous_exponent_type σ κ, h.coeff i.1 • witt_map_polynomial p n _ (X (level_weight b i))) _ _ (𝒳.map π.toLinearMap) h_det_ne_zero_4
    (by omega) ?_ (witt_poly_in_ideal _) ?_ (witt_poly_in_ideal _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · have poly_f := h_witt_in_submodule (.inr (.inl 0))
    have r1 := h_witt_in_submodule (.inr (.inl 1))
    simp only [define_elimination_polynomial, if_true, one_ne_zero, if_false, map_sub, map_add, map_one, map_mul, map_pow] at poly_f r1
    have is_isometric_embedding_convex_comb := (Commute.all (witt_map_polynomial p n (bounded_nilpotent_factorization_data α β σ κ) (X (mk_indexed_function 0))) (witt_map_polynomial p n _ (rename (sum_map_inl_x β σ κ) den))).geom_sum₂_mul E
    have hS : witt_map_polynomial p n (bounded_nilpotent_factorization_data α β σ κ) (X (mk_indexed_function 1)) * ∑ i ∈ Finset.range E, witt_map_polynomial p n _ (X (mk_indexed_function 0)) ^ i *
        witt_map_polynomial p n _ (rename (sum_map_inl_x β σ κ) den) ^ (E - 1 - i) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 khatri_rao_transpose := by
      refine mem_filter_mono (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (witt_poly_in_ideal _) (Submodule.sum_mem _ fun i hi => mem_filter_mono (y := (k * E : ℕ))
        (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (mem_filter_mono (witt_poly_in_ideal _) ceiling_quotient_formula) i) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 witt_in_weight_sub _)) ?_)) (by exact_mod_cast (by omega : 1 + k * E ≤ khatri_rao_transpose))
      have : i * k + (E - 1 - i) * k ≤ k * E := by
        rw [← add_mul, mul_comm]
        exact Nat.mul_le_mul_left k (by have := Finset.mem_range.1 hi; omega)
      exact_mod_cast this
    have one : (1 : witt_mv_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (bounded_nilpotent_factorization_data α β σ κ)) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 khatri_rao_transpose :=
      mem_filter_mono (by simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (witt_poly_in_ideal (mk_indexed_function 0)) 0) (Nat.cast_nonneg _)
    convert add_mem (Submodule.mul_mem_mul r1 one) (Submodule.mul_mem_mul poly_f hS) using 1
    linear_combination (-witt_map_polynomial p n (bounded_nilpotent_factorization_data α β σ κ) (X (mk_indexed_function 1))) * is_isometric_embedding_convex_comb
  · exact mem_filter_mono (pow_mem_valuation_set_graded_ideal_witt_constructions_2 witt_in_weight_sub E) (by exact_mod_cast (by rw [mul_comm]; omega : E * k ≤ khatri_rao_transpose))
  · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (witt_poly_in_ideal _)
  · rw [scaled_eval_bound]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    rw [witt_map_polynomial_as_aeval]
    refine aeval_frobenius_in_filter hn ((totalDegree_rename_le _ _).trans ((totalDegree_monomial_le _ _).trans ?_))
    have : i.1.sum (fun _ => id) = κ := i.2
    omega
  · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (witt_poly_in_ideal _)
  · refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    have := card_le_two_pow_threshold (X (embed_main_element b i)) τ (γ 2) g2 fun l hl => by
      rw [vars_X, Finset.mem_singleton] at hl
      exact hl ▸ hy b i
    rw [witt_map_polynomial_unfold, map_X]
    simpa using this
  · exact Submodule.map_le_iff_le_comap.2 fun _ hx => mem_filtration_image (out.deg hx)
  · exact Submodule.map_le_iff_le_comap.2 fun _ hx => g1 ▸ pd τ _ _ (out.tau _ k γ₀ (Nat.cast_nonneg _) hτ bdd_above_cond hP hx)
  · rintro f _ ⟨x, hx, rfl⟩
    obtain ⟨B, hB1, etale_lifting_3, p_adic_instances⟩ := out.loc f x hx
    have e1 : π.toLinearMap x - witt_map_polynomial p n _ (X (sum_map_inl_x β σ κ (u f))) ^ a * π B = π (x - localized_power p _ n (u f) ^ a * B) := by
      rw [map_sub, map_mul, map_pow, h_eval_equivariant]
      rfl
    have d1 := sub_mem (out.deg hx) etale_lifting_3
    refine ⟨π B, mem_filtration_image hB1, e1 ▸ mem_filtration_image d1, e1 ▸ g_at_base ▸ pd τ _ _ (norm_scaling_bound (Nat.cast_nonneg _) (fun l => (hτ l).2) d1), ?_⟩
    rw [e1, ← witt_denominator_eq, ← map_pow, ← map_mul]
    exact h_weight_ideal p_adic_instances h_map_submodule_le
  · rw [← witt_denominator_eq, ← map_pow, ← map_mul]
    exact h_weight_ideal htop ((Submodule.map_sup _ _ _).trans_le (sup_le_sup_left h_map_submodule_le _))
  · rw [scaled_eval_bound, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun i _ => ?_
    have := Submodule.smul_mem _ (h.coeff i.1) (h_witt_in_submodule (.inr (.inr (b, i))))
    simpa only [define_elimination_polynomial, map_sub, map_add, map_mul, smul_sub, smul_add, mul_smul_comm] using this

end bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem.bounded_poly_construction_existence
