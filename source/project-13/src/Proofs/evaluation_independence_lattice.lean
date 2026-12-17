import Proofs.lattice_approximation_ladder

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

namespace averaged_shift_distance_bound

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {n : ℕ}

def restrict_evaluation_to_finset {N : ℕ} (E : product_finite_type → Fin (n + 1) → ZMod N) (T : Finset (Fin (n + 1))) : product_finite_type → T → ZMod N :=
  fun ω b => E ω b

theorem independence_from_predicate_split {N : ℕ} [NeZero N] {Δ : Type} {E : product_finite_type → Fin (n + 1) → ZMod N} {Z : product_finite_type → Δ}
    (hE : uniform_random_variable E)
    (h_indep_5 : Indep E Z) {T : Finset (Fin (n + 1))} {b : Fin (n + 1)} (hb : b ∉ T) :
    Indep (fun ω => E ω b) (shifted_pair (restrict_evaluation_to_finset E T) Z) :=
  indep_swap_pair (uniform_random_variable.family_property_independence (E := fun α ω => E ω α) hE (i := fun t : T => t.1) fun t h =>
      hb (h ▸ t.2))
    (h_indep_5.mono (fun _ _ e => congrArg (fun f : Fin (n + 1) → ZMod N => (f b, fun t : T => f t)) e)
        fun _ _ e => e)

theorem shift_preserves_smoothness {N : ℕ} [NeZero N] {E : product_finite_type → Fin (n + 1) → ZMod N} (hE : uniform_random_variable E) (i : Fin n)
    (v : ℤ) :
    uniform_random_variable (polynomial_coefficient_update E i v) := by
  let f : (Fin (n + 1) → ZMod N) →+ (Fin n → ZMod N) :=
    AddMonoidHom.mk' (fun e a => if a = i then e a.castSucc + v * e i.succ else e a.castSucc) fun e
        e' => by
      funext a
      by_cases ha : a = i <;> simp [ha]
      ring
  have hs : i.succ ≠ i.castSucc := (Fin.castSucc_lt_succ : i.castSucc < i.succ).ne'
  have hf : Function.Surjective f := fun u => by
    refine ⟨fun b => (Fin.snoc u 0 : Fin (n + 1) → ZMod N) b -
      if b = i.castSucc then v * (Fin.snoc u 0 : Fin (n + 1) → ZMod N) i.succ else 0, ?_⟩
    funext a
    by_cases ha : a = i <;> simp [f, ha, hs, Fin.castSucc_inj]
  exact hE.comp (surj_hom_preserves_independence f hf)

variable {l : ℝ≥0} {η : ℝ} {D : dense_data_structure W}

theorem g_j_in_cone (L : step_finite_decomposition D η l) (embed_extended_into_augmented : probabilistic_independence_bounds.sieve_parameter_conditions p η l) {j : ℕ} (hj : j ≤ n)
    {E : product_finite_type → ZMod (p ^ n)}
    (hE : uniform_random_variable E) : is_nonpositive_on_special_set (epsilon_bound_lo η l • (L.G j).up n E) ∧ stabilizer_of_fixed_point E (epsilon_bound_lo η l • (L.G j).up n E) :=
  have h := ((L.good j).G_up_n_properties embed_extended_into_augmented hj).1
  ⟨(h.top_and_satisfy E hE).smul _, cond_set_closed_smul (h.eqv.flat_implies hE) _⟩

theorem valuation_sum_scaling_identity (sum_decomposition : fold_decomposition) (h_linear_comb_dist : linear_combination_additivity_lattice_approximation_construction_3) (L : step_finite_decomposition D η l) {k : ℕ}
    {c : Fin k → ℤ}
    {E : product_finite_type → Fin (n + 1) → ZMod (p ^ n)} {Δ : Type} {Z : product_finite_type → Δ} {y : Fin k → W.M.F}
    (J : Fin n → W.M.F)
    (left_kernel_of_one_minus_eps : ∀ a, J a = epsilon_bound_lo η l • (L.G (n - a)).up n fun ω => E ω a.castSucc)
    (embed_extended_into_augmented : probabilistic_independence_bounds.sieve_parameter_conditions p η l)
    (hc : Function.Injective fun a => (c a : ZMod p)) (hE : uniform_random_variable E) (h_indep_5 : Indep E Z)
    (hy : ∀ v, stabilizer_of_fixed_point Z (y v))
    (T : Finset (Fin n)) : morphism_evaluation_at_points p c (fun v => box_finset_sum T J ⊞₂ y v) 0 =
        (k : ℝ≥0) • box_finset_sum T J ⊞₂ morphism_evaluation_at_points p c y 0 := by
  have hunif : ∀ b : Fin (n + 1), uniform_random_variable fun ω => E ω b :=
      fun b => uniform_random_variable.one_2 (E := fun α ω => E ω α) hE b
  have h_in_restrict_support : ∀ a, is_nonpositive_on_special_set (J a) ∧ stabilizer_of_fixed_point (fun ω => E ω a.castSucc) (J a) := fun a => by
    rw [left_kernel_of_one_minus_eps]; exact g_j_in_cone L embed_extended_into_augmented (Nat.sub_le n a) (hunif _)
  have hind : mutually_independent fun a (ω : product_finite_type) => E ω (Fin.castSucc a) :=
    (indep_pi_family_iff.1 (uniform_random_variable.sum_option_equiv (E := fun α ω => E ω α) hE (Fin.castSucc_injective n))).2
  have hc' : Function.Injective fun a => ((c a : ℤ) : AlgebraicClosure (ZMod p)) := fun a b h =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
        (by rw [map_intCast, map_intCast]; exact h))
  induction T using Finset.induction_on with
  | empty => simp [box_finset_sum]
  | insert a T ha ih =>
    have hi : Indep (fun ω => E ω a.castSucc) (shifted_pair (restrict_evaluation_to_finset E (T.image Fin.castSucc)) Z) :=
      independence_from_predicate_split hE h_indep_5 (by simpa [Fin.castSucc_inj] using ha)
    have hT : stabilizer_of_fixed_point (shifted_pair (restrict_evaluation_to_finset E (T.image Fin.castSucc)) Z) (box_finset_sum T J) :=
        (config_range_nonempty_closed _).1.box_finset_sum fun b hb =>
      (h_in_restrict_support b).2.mono fun _ _ e => congrFun (Prod.ext_iff.1 e).1
          ⟨b.castSucc, Finset.mem_image_of_mem _ hb⟩
    have hy' : ∀ v, stabilizer_of_fixed_point (shifted_pair (restrict_evaluation_to_finset E (T.image Fin.castSucc)) Z) (y v) := fun v =>
      (hy v).mono fun _ _ e => (Prod.ext_iff.1 e).2
    have hH : stabilizer_of_fixed_point (shifted_pair (restrict_evaluation_to_finset E (T.image Fin.castSucc)) Z) (morphism_evaluation_at_points p c y 0) := eval_preserves_valuation_condition hc' hy' 0
    rw [sum_decomposition hind (fun b => h_in_restrict_support b) (Finset.mem_insert_self a T), Finset.erase_insert ha]
    simp only [fun v => (isometry_and_assoc_independent hi (h_in_restrict_support a).1 (h_in_restrict_support a).2 hT (hy' v)).2.symm]
    rw [left_kernel_of_one_minus_eps a, h_linear_comb_dist L embed_extended_into_augmented (Nat.sub_le n a) hc (hunif _) hi (fun v => cond_set_closed_add hT (hy' v)) _ 0,
        ih, smul_sup_2,
      mul_smul, ← left_kernel_of_one_minus_eps a]
    exact (isometry_and_assoc_independent hi ((h_in_restrict_support a).1.smul k) (cond_set_closed_smul (h_in_restrict_support a).2 k) (cond_set_closed_smul hT k) hH).2

end averaged_shift_distance_bound

open averaged_shift_distance_bound in
theorem main_result_module_lattice_approximation_construction (sum_decomposition : fold_decomposition) (h_linear_comb_dist : linear_combination_additivity_lattice_approximation_construction_3) (h_two_level_decomp : linear_combination_split_and_distance) :
    averaged_shift_distance_bound := by
  intro p _ _ W _ n k l t η Δ D L c E Z y i embed_extended_into_augmented ht hη hk hlk hc hE h_indep_5 hy
  have hunif : ∀ b : Fin (n + 1), uniform_random_variable fun ω => E ω b :=
      fun b => uniform_random_variable.one_2 (E := fun α ω => E ω α) hE b
  have opaque_X_property_from_group_data := i.isLt
  obtain ⟨O, hO⟩ : ∃ O : Finset (Fin n), ∀ a, a ∈ O ↔ a ≠ i ∧ (a : ℕ) ≠ i + 1 :=
    ⟨Finset.univ.filter fun a => a ≠ i ∧ (a : ℕ) ≠ i + 1, fun a => by simp⟩
  have hsucc : i.succ ∉ O.image Fin.castSucc := by
    simp only [Finset.mem_image, hO, not_exists, not_and]
    intro a ha e
    exact ha.2 (by simpa [Fin.ext_iff] using e)
  have hcast : i.castSucc ∉ insert i.succ (O.image Fin.castSucc) := by
    simp only [Finset.mem_insert, Finset.mem_image, hO, not_or, not_exists, not_and]
    exact ⟨(Fin.castSucc_lt_succ : i.castSucc < i.succ).ne, fun a ha e =>
        ha.1 (Fin.castSucc_injective n e)⟩
  have h₁₂ : Indep (fun ω => E ω i.castSucc)
      (shifted_pair (fun ω => E ω i.succ) (shifted_pair (restrict_evaluation_to_finset E (O.image Fin.castSucc)) Z)) :=
    (independence_from_predicate_split hE h_indep_5 hcast).mono (fun _ _ e => e) fun _ _ e =>
      Prod.ext (congrFun (Prod.ext_iff.1 e).1 ⟨i.succ, Finset.mem_insert_self _ _⟩)
        (Prod.ext (funext fun b => congrFun (Prod.ext_iff.1 e).1 ⟨b, Finset.mem_insert_of_mem b.2⟩)
          (Prod.ext_iff.1 e).2)
  have hind : Indep (shifted_pair (fun ω => E ω i.castSucc) fun ω => E ω i.succ)
      (shifted_pair (restrict_evaluation_to_finset E (O.image Fin.castSucc)) Z) := (h₁₂.shift_assoc (independence_from_predicate_split hE h_indep_5 hsucc)).1
  have bound_monotone_exponent : uniform_random_variable (shifted_pair (fun ω => E ω i.castSucc) fun ω => E ω i.succ) :=
    indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨hunif _, hunif _, h₁₂.mono (fun _ _ e => e) fun _ _ e => (Prod.ext_iff.1 e).1⟩
  obtain ⟨x, hx⟩ : ∃ x : ℤ → W.M.F, ∀ s, x s = epsilon_bound_lo η l • (L.G (n - (i + 1) + 1)).up n
      (span_scaled_element (fun ω => E ω i.castSucc) (fun ω => E ω i.succ) s) ⊞₂
        epsilon_bound_lo η l • (L.G (n - (i + 1))).up n fun ω => E ω i.succ := ⟨_, fun _ => rfl⟩
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ : ∃ J : Fin n → W.M.F, ∀ a, J a = epsilon_bound_lo η l • (L.G (n - a)).up n fun ω =>
      E ω a.castSucc :=
    ⟨_, fun _ => rfl⟩
  have h_in_restrict_support : ∀ a, is_nonpositive_on_special_set (J a) ∧ stabilizer_of_fixed_point (fun ω => E ω a.castSucc) (J a) := fun a => by
    rw [left_kernel_of_one_minus_eps]; exact g_j_in_cone L embed_extended_into_augmented (Nat.sub_le n a) (hunif _)
  have hih_result : stabilizer_of_fixed_point (shifted_pair (restrict_evaluation_to_finset E (O.image Fin.castSucc)) Z) (box_finset_sum O J) :=
      (config_range_nonempty_closed _).1.box_finset_sum fun b hb =>
    (h_in_restrict_support b).2.mono fun _ _ e => congrFun (Prod.ext_iff.1 e).1
        ⟨b.castSucc, Finset.mem_image_of_mem _ hb⟩
  have hln : ∀ v : ℤ, (fun ω => polynomial_coefficient_update E i v ω i) =
      span_scaled_element (fun ω => E ω i.castSucc) (fun ω => E ω i.succ) v :=
    fun v => by funext ω; simp [polynomial_coefficient_update, span_scaled_element]
  have h_stabilizer_2 : ∀ v, stabilizer_of_fixed_point (shifted_pair (fun ω => E ω i.castSucc) fun ω => E ω i.succ) (x v) := fun v => by
    have hS := ((indep_pi_family_iff (E := fun a ω => polynomial_coefficient_update E i v ω a)).1 (shift_preserves_smoothness hE i v)).1 i
    rw [hln] at hS
    rw [hx]
    refine cond_set_closed_add ((g_j_in_cone L embed_extended_into_augmented (by omega) hS).2.mono fun ω ω' e => ?_)
      ((g_j_in_cone L embed_extended_into_augmented (by omega) (hunif _)).2.mono fun _ _ e => (Prod.ext_iff.1 e).2)
    simp only [span_scaled_element, shifted_pair, Prod.mk.injEq] at e ⊢
    rw [e.1, e.2]
  have hsplit : ∀ v : ℤ, is_nonpositive_on_special_set (x v) ∧ g_interpolation_def L n (polynomial_coefficient_update E i v) = x v ⊞₂ box_finset_sum O J := fun v => by
    obtain ⟨hS, term_nkyszu⟩ := (indep_pi_family_iff (E := fun a ω => polynomial_coefficient_update E i v ω a)).1 (shift_preserves_smoothness hE i v)
    obtain ⟨index_set_from_subset, h_index_set_def⟩ : ∃ index_set_from_subset : Fin n → W.M.F, index_set_from_subset = fun a : Fin n =>
        epsilon_bound_lo η l • (L.G (n - a)).up n fun ω => polynomial_coefficient_update E i v ω a :=
      ⟨_, rfl⟩
    have hm : ∀ a, is_nonpositive_on_special_set (index_set_from_subset a) ∧ stabilizer_of_fixed_point (fun ω => polynomial_coefficient_update E i v ω a) (index_set_from_subset a) := fun a => by
      rw [h_index_set_def]; exact g_j_in_cone L embed_extended_into_augmented (Nat.sub_le n a) (hS a)
    obtain ⟨𝒦, cone_indep_bounds, hmem, hN⟩ := exists_convex_set_containing_family term_nkyszu hm
    have interpolation_eq_sum : g_interpolation_def L n (polynomial_coefficient_update E i v) = box_finset_sum Finset.univ index_set_from_subset := by rw [h_index_set_def]; rfl
    have hon : index_set_from_subset i = epsilon_bound_lo η l • (L.G (n - (i + 1) + 1)).up n
        (span_scaled_element (fun ω => E ω i.castSucc) (fun ω => E ω i.succ) v) := by
      rw [h_index_set_def]; dsimp only
      rw [hln, show n - (↑i + 1) + 1 = n - ↑i by omega]
    have h_comap_bound : box_finset_sum O index_set_from_subset = box_finset_sum O J := by
      simp only [box_finset_sum]
      congr 1
      refine List.map_congr_left fun a ha => ?_
      rw [h_index_set_def, left_kernel_of_one_minus_eps]
      simp [polynomial_coefficient_update, ((hO a).1 (Finset.mem_toList.1 ha)).1]
    rw [interpolation_eq_sum, sum_decomposition term_nkyszu hm (Finset.mem_univ i)]
    rcases Nat.lt_or_ge (i + 1) n with h | h
    · have hi' : (⟨i + 1, h⟩ : Fin n) ∈ Finset.univ.erase i :=
        Finset.mem_erase.2 ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
      have h_prod_bound : (Finset.univ.erase i).erase ⟨i + 1, h⟩ = O := by
        ext a
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, hO, ne_eq, Fin.ext_iff]
        tauto
      have h_sum_eq_3 : index_set_from_subset ⟨i + 1, h⟩ = epsilon_bound_lo η l • (L.G (n - (i + 1))).up n fun ω => E ω i.succ := by
        rw [h_index_set_def]
        simp only [polynomial_coefficient_update, show (⟨i + 1, h⟩ : Fin n) ≠ i by simp [Fin.ext_iff], ↓reduceIte]
        rfl
      have hxv : x v = index_set_from_subset i ⊞₂ index_set_from_subset ⟨i + 1, h⟩ := by rw [hx, hon, h_sum_eq_3]
      refine ⟨hxv ▸ hN _ (cone_indep_bounds.box _ (hmem i) _ (hmem _)), ?_⟩
      rw [sum_decomposition term_nkyszu hm hi', ← convex_hull_like_set.shift_assoc cone_indep_bounds (hmem i) (hmem _)
        (cone_structure_probabilistic_independence_bounds.box_finset_sum ⟨cone_indep_bounds.zero, cone_indep_bounds.smul, cone_indep_bounds.box⟩ fun a _ => hmem a), h_prod_bound, h_comap_bound, hxv]
    · have h_prod_bound : Finset.univ.erase i = O := by
        ext a
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, hO]
        exact ⟨fun ha => ⟨ha, by have := a.isLt; omega⟩, And.left⟩
      have hxv : x v = index_set_from_subset i := by
        rw [hx, ← hon, show n - (↑i + 1) = 0 by omega, L.zero]
        simp only [modular_function_space.up, normed_smul_metric_space.norm_smul_zero, infop_zero_right]
      exact ⟨hxv ▸ hN _ (hmem i), by rw [h_prod_bound, h_comap_bound, hxv]⟩
  have v_le_bound_expr : ∀ (v : ℤ) (w : W.M.F), stabilizer_of_fixed_point Z w → g_interpolation_def L n (polynomial_coefficient_update E i v) ⊞₂ w =
      x v ⊞₂ (box_finset_sum O J ⊞₂ w) :=
    fun v w hw => by
      rw [(hsplit v).2]
      exact (isometry_and_assoc_independent hind (hsplit v).1 (h_stabilizer_2 v) hih_result
          (hw.mono fun _ _ e => (Prod.ext_iff.1 e).2)).2.symm
  have hc' : Function.Injective fun a => ((c a : ℤ) : AlgebraicClosure (ZMod p)) := fun a b h =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
        (by rw [map_intCast, map_intCast]; exact h))
  have hH : stabilizer_of_fixed_point Z (morphism_evaluation_at_points p c y 0) := eval_preserves_valuation_condition hc' hy 0
  have poly_arg_vanishes : ∀ v, stabilizer_of_fixed_point (shifted_pair (restrict_evaluation_to_finset E (O.image Fin.castSucc)) Z) (box_finset_sum O J ⊞₂ y v) := fun v =>
    cond_set_closed_add hih_result ((hy v).mono fun _ _ e => (Prod.ext_iff.1 e).2)
  have h_lift_preserves_pair := h_two_level_decomp L embed_extended_into_augmented (by omega) hk hc bound_monotone_exponent hind poly_arg_vanishes hx 0
  have transition_matrix_existence : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [show (fun v => g_interpolation_def L n (polynomial_coefficient_update E i (c v)) ⊞₂ y v) = fun v =>
      x (c v) ⊞₂ (box_finset_sum O J ⊞₂ y v) from
      funext fun v => v_le_bound_expr _ _ (hy v), h_lift_preserves_pair.1,
          valuation_sum_scaling_identity sum_decomposition h_linear_comb_dist L J left_kernel_of_one_minus_eps embed_extended_into_augmented hc hE h_indep_5 hy O,
    v_le_bound_expr 0 _ (cond_set_closed_smul hH _), smul_sup_2, smul_sup_2, smul_smul, inv_mul_cancel₀ transition_matrix_existence, one_smul]
  refine (shift_isometry _ _ _ _).trans ?_
  rw [dist_self, add_zero,
    show x 0 = (k : ℝ≥0)⁻¹ • (k : ℝ≥0) • x 0 by
      rw [smul_smul, inv_mul_cancel₀ transition_matrix_existence, one_smul], ultrametric_quotient_smul_dist,
    NNReal.coe_inv, NNReal.coe_natCast]
  have h_k_le_d : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h_eta_bound_3 : η * t ^ 2 ≤ 1 := by
    calc η * t ^ 2 ≤ t⁻¹ ^ 2 * t ^ 2 := by gcongr
      _ = 1 := by field_simp
  have hsq : dist (morphism_evaluation_at_points p c (fun v => x (c v)) 0) ((k : ℝ≥0) • x 0) ^ 2 * t ^ 2 ≤ (2 * k) ^ 2 := by
    rw [h_lift_preserves_pair.2, hi_embedding, lo]
    have h_sq_le_sq : (l : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ l.2 hlk 2
    calc (((l : ℝ) * (1 + η / 2)) ^ 2 - ((l : ℝ) * (1 - η / 4)) ^ 2) * t ^ 2 =
          ((l : ℝ) ^ 2 * (η * t ^ 2)) * (3 / 2 + 3 * η / 16) := by ring
      _ ≤ ((l : ℝ) ^ 2 * 1) * 2 := mul_le_mul (mul_le_mul_of_nonneg_left h_eta_bound_3 (sq_nonneg _))
          (by linarith [embed_extended_into_augmented.eta_lt_quarter]) (by linarith [embed_extended_into_augmented.eta_pos]) (by positivity)
      _ ≤ (2 * k) ^ 2 := by nlinarith
  have iterated_deriv_eq : dist (morphism_evaluation_at_points p c (fun v => x (c v)) 0) ((k : ℝ≥0) • x 0) ≤ 2 * k / t := by
    rw [le_div_iff₀ ht]
    nlinarith [dist_nonneg (x := morphism_evaluation_at_points p c (fun v => x (c v)) 0) (y := (k : ℝ≥0) • x 0)]
  calc (k : ℝ)⁻¹ * dist (morphism_evaluation_at_points p c (fun v => x (c v)) 0) ((k : ℝ≥0) • x 0) ≤ (k : ℝ)⁻¹ * (2 * k / t) :=
        mul_le_mul_of_nonneg_left iterated_deriv_eq (by positivity)
    _ = 2 / t := by field_simp

end bounded_height_framework.E.lattice_approximation_construction

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

namespace evaluation_distance_and_column_properties

theorem distance_sum_inequality {X σ : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (s : Finset σ)
    (x y : σ → X) :
    dist (box_finset_sum s x) (box_finset_sum s y) ≤ ∑ a ∈ s, dist (x a) (y a) := by
  rw [box_finset_sum, box_finset_sum, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (shift_isometry _ _ _ _).trans (add_le_add le_rfl ih)

theorem column_preserves_property_evaluation_distance_and_column_properties {k N : ℕ} [NeZero N] {E : product_finite_type → Fin k → ZMod N} (hE : uniform_random_variable E) (a : Fin k) :
    uniform_random_variable fun ω => E ω a :=
  hE.comp (surj_hom_preserves_independence (Pi.evalAddMonoidHom (fun _ => ZMod N) a)
    fun y => ⟨Pi.single a y, by simp⟩)

theorem shift_preserves_smoothness {n N : ℕ} [NeZero N] {E : product_finite_type → Fin (n + 1) → ZMod N} (hE : uniform_random_variable E) (i : Fin n)
    (v : ℤ) :
    uniform_random_variable (polynomial_coefficient_update E i v) := by
  let φ : (Fin (n + 1) → ZMod N) →+ (Fin n → ZMod N) :=
    AddMonoidHom.mk' (fun e a => if a = i then e a.castSucc + v * e i.succ else e a.castSucc) fun e
        e' => by
      funext a
      by_cases h : a = i
      · simp [h]
        ring
      · simp [h]
  have ne : i.succ ≠ i.castSucc := (Fin.castSucc_lt_succ (i := i)).ne'
  have surj : Function.Surjective φ := fun y => by
    let y' : Fin (n + 1) → ZMod N := Fin.snoc (α := fun _ => ZMod N) y 0
    refine ⟨fun b => y' b - if b = i.castSucc then v * y' i.succ else 0, funext fun a => ?_⟩
    by_cases ha : a = i
    · subst ha
      simp [φ, y', ne, Fin.snoc_castSucc]
    · simp [φ, y', ha, Fin.snoc_castSucc]
  exact hE.comp (surj_hom_preserves_independence φ surj)

theorem rapidly_decreasing_sequence_strict {n : ℕ} {q : ℕ → ℕ} {J : ℝ} (left_kernel_of_one_minus_eps : 1 < J) (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i)
    (norm_inv_two_rat_le_one : ∀ i, 2 ≤ q i) {a b : ℕ} (hab : a < b) (hb : b ≤ n) : q b < q a := by
  induction b with
  | zero => omega
  | succ b ih =>
    have step : q (b + 1) < q b := by
      have h1 := hq b (by omega)
      have h2 : (1 : ℝ) < J ^ 45 := one_lt_pow₀ left_kernel_of_one_minus_eps (by norm_num)
      have h3 : (2 : ℝ) ≤ q (b + 1) := by exact_mod_cast norm_inv_two_rat_le_one (b + 1)
      exact_mod_cast (by nlinarith : (q (b + 1) : ℝ) < q b)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hab with h | rfl
    · exact step.trans (ih h (by omega))
    · exact step

theorem distinct_names_from_growth_condition {n : ℕ} {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : chain_of_boxes n q) {J : ℝ} (left_kernel_of_one_minus_eps : 1 < J)
    (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) (norm_inv_two_rat_le_one : ∀ i, 2 ≤ q i) {a b : ℕ} (hab : a ≠ b)
    (ha : a ≤ n)
    (hb : b ≤ n) : c.name a ≠ c.name b := by
  intro h
  have e : q a - 2 = q b - 2 := congrArg Prod.fst h
  have := norm_inv_two_rat_le_one a
  have := norm_inv_two_rat_le_one b
  rcases Nat.lt_or_gt_of_ne hab with h' | h'
  · have := rapidly_decreasing_sequence_strict left_kernel_of_one_minus_eps hq norm_inv_two_rat_le_one h' hb
    omega
  · have := rapidly_decreasing_sequence_strict left_kernel_of_one_minus_eps hq norm_inv_two_rat_le_one h' ha
    omega

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense]

theorem scalar_action_commutes_with_lift {n : ℕ} {l : ℝ≥0} {η : ℝ} {D : dense_data_structure W} (L : step_finite_decomposition D η l)
    (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l)
    {F : product_finite_type → Fin n → ZMod (p ^ n)} (hF : uniform_random_variable F) (g : equiv_relabeling_as_monodromy_matrix) : g • g_interpolation_def L n F =
        g_interpolation_def L n (loc_rename g F) := by
  rw [g_interpolation_def, g_interpolation_def, smul_finsum_x]
  refine congrArg _ (funext fun a => ?_)
  rw [smul_comm, ((L.good (n - a)).G_up_n_properties h (Nat.sub_le n a)).1.eqv g _ (column_preserves_property_evaluation_distance_and_column_properties hF a)]
  rfl

theorem distance_bound_under_agreement_condition {n : ℕ} {l θ R : ℝ≥0} {t J η : ℝ} {D : dense_data_structure W} (L : step_finite_decomposition D η l)
    (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) (hN : parameter_constraints_structure_lattice_approximation_construction p n l θ R t J) {j : ℕ} (hj : j ≤ n)
    {A C : product_finite_type → ZMod (p ^ n)}
    (hA : uniform_random_variable A) (hC : uniform_random_variable C) (hτ : probability_x (fun ω => A ω ≠ C ω) ≤ 2 * J⁻¹ ^ 3) :
    dist (epsilon_bound_lo η l • (L.G j).up n A) (epsilon_bound_lo η l • (L.G j).up n C) ≤ 1 / 2 := by
  have r := (L.good j).G_up_n_properties h hj
  have left_kernel_of_one_minus_eps : 16 ≤ J := by nlinarith [hN.entropy_entropy_decomposition_determinant.2.1, hN.entropy_entropy_decomposition_determinant.2.2]
  have hi : J⁻¹ ≤ 1 / 16 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) left_kernel_of_one_minus_eps
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
  have g_nonzero_tau : 0 ≤ 2 * J⁻¹ ^ 3 := by positivity
  have hτ2 : 2 * J⁻¹ ^ 3 ≤ 1 / 2 := by
    have := pow_le_pow_left₀ kernel_preservation_bounded_height_polynomials_and_eigenform_exi hi 3
    norm_num at this ⊢
    linarith
  have m := equiv_dist_upper_bound (equivalence_preserved_under_scaling r.1.eqv (epsilon_bound_lo η l)) (correlated_preserves_order.1 (r.2.2.1.smul (epsilon_bound_lo η l))) hA hC hτ hτ2
  have hcard : Real.log (Fintype.card (ZMod (p ^ n))) ≤ J := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    exact hN.entropy_entropy_decomposition_determinant.1.trans hN.entropy_entropy_decomposition_determinant.2.2
  have hlo : (epsilon_bound_lo η l : ℝ) ≤ l := by
    rw [epsilon_bound_lo, Real.coe_toNNReal']
    refine max_le ?_ l.2
    unfold lo
    nlinarith [h.eta_pos, l.2]
  have hsq : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log
      (Fintype.card (ZMod (p ^ n)))) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) :=
    Real.sqrt_le_sqrt (by gcongr)
  have f := hN.entropy_bound_expression
  have s0 := Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)
  have s1 := Real.sqrt_nonneg
    (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ n))))
  have relative_measure_of_cell_submodule : (0 : ℝ) ≤ epsilon_bound_lo η l := NNReal.coe_nonneg _
  nlinarith [mul_le_mul hlo hsq s1 l.2]

end evaluation_distance_and_column_properties

theorem module_instance_declaration : evaluation_distance_and_column_properties := by
  intro p _ _ W _ n l θ R t J η δ D L q _ c I u i v E hN hP hq norm_inv_two_rat_le_one hI hu hA boolean_component_weight hE aux_hypothesis
  have left_kernel_of_one_minus_eps : 16 ≤ J := by nlinarith [hN.entropy_entropy_decomposition_determinant.2.1, hN.entropy_entropy_decomposition_determinant.2.2]
  have hJ1 : (1 : ℝ) < J := by linarith
  have hi1 : (i : ℕ) + 1 ≤ n := i.2
  have h_le_bound := (c.two_element_finset i).1
  have h_extra_bound := (c.two_element_finset i).2
  set g := (c.box i).g v with hg
  have h_aeval_eq_5 : Renaming g.1 I := by
    refine ((c.box i).multi_poly_index_map v).mono ?_
    rw [h_le_bound, h_extra_bound]
    exact Finset.insert_subset_iff.2 ⟨hI i i.2.le, Finset.singleton_subset_iff.2 (hI (i + 1) hi1)⟩
  have hfix : ∀ a : Fin n, a ≠ i → loc_rename g (c.X a) = c.X a := by
    intro a ha
    by_cases ha' : (a : ℕ) = i + 1
    · have := (c.box i).variable_inl_shifted v
      rw [h_extra_bound] at this
      rcases a with ⟨a, main_implication_one_holds_number_theoretic_transfer⟩
      simp only at ha'
      subst ha'
      exact this
    · refine Renaming.renaming_fixes_disjoint ((c.box i).multi_poly_index_map v) ?_ (depends_on_singleton_modular_update_probability_2 _ _)
      rw [h_le_bound, h_extra_bound, Finset.disjoint_singleton_right]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨evaluation_distance_and_column_properties.distinct_names_from_growth_condition c hJ1 hq norm_inv_two_rat_le_one (fun e => ha (Fin.ext e)) a.2.le i.2.le,
        evaluation_distance_and_column_properties.distinct_names_from_growth_condition c hJ1 hq norm_inv_two_rat_le_one ha' a.2.le hi1⟩
  have h_g_le_x : loc_rename g (c.X i) = shift_label (c.X i) fun ω => (v : ℤ) * zmod_to_int_lift (c.X (i + 1)) ω := by
    have := (c.box i).variable_inl v
    rw [h_le_bound, h_extra_bound] at this
    exact this
  have h_measurable_coords : ∀ a : ℕ, a ≤ n → measurable_wrt (c.X a) (coordinate_projection_probabilistic_independence_bounds I) := fun a ha =>
    kernel_distance_bounds.depends_on_subset ((depends_on_singleton_modular_update_probability_2 _ _).mono
      (Finset.coe_subset.2 (Finset.singleton_subset_iff.2 (hI a ha))))
  have hXs : ∀ {k : ℕ} (f : Fin k → ℕ), (∀ a, f a ≤ n) →
      measurable_wrt (fun ω a => int_to_zmod_reduction (p ^ n) (zmod_to_int_lift (c.X (f a))) ω) (coordinate_projection_probabilistic_independence_bounds I) := fun f hf ω ω' e =>
    funext fun a => by
      show ((zmod_to_int_lift (c.X (f a)) ω : ℤ) : ZMod (p ^ n)) = ((zmod_to_int_lift (c.X (f a)) ω' : ℤ) : ZMod (p ^ n))
      rw [zmod_to_int_lift, zmod_to_int_lift, h_measurable_coords _ (hf a) ω ω' e]
  have hB : uniform_random_variable (polynomial_coefficient_update E i v) := evaluation_distance_and_column_properties.shift_preserves_smoothness hE i v
  have hBI : Indep (polynomial_coefficient_update E i v) (coordinate_projection_probabilistic_independence_bounds I) :=
    sieve_projection_bounds.indep_trans_left aux_hypothesis fun ω ω' e => by unfold polynomial_coefficient_update; rw [e]
  have h_mem_t_2 : measurable_wrt (coordinate_projection_probabilistic_independence_bounds I) (loc_rename g⁻¹ (coordinate_projection_probabilistic_independence_bounds I)) := by
    have d : measurable_wrt (loc_rename g (coordinate_projection_probabilistic_independence_bounds I)) (coordinate_projection_probabilistic_independence_bounds I) :=
      kernel_distance_bounds.depends_on_subset (independent_family_measure.rename_preserves_depends_on h_aeval_eq_5 fun ω ω' e =>
        funext fun m => e m (Finset.mem_coe.2 m.2))
    simpa only [group_action_inverse_compose] using renaming_stabilizer_and_projections.preserved_under_map_renaming_stabilizer_and_projections d g⁻¹
  have hF : uniform_random_variable (loc_rename g⁻¹ (polynomial_coefficient_update E i v)) := hB.loc_rename g⁻¹
  have hFI : Indep (loc_rename g⁻¹ (polynomial_coefficient_update E i v)) (coordinate_projection_probabilistic_independence_bounds I) := sieve_projection_bounds.indep_trans_right (hBI.loc_rename g⁻¹) h_mem_t_2
  set F' : product_finite_type → Fin n → ZMod (p ^ n) := fun ω a =>
      loc_rename g⁻¹ (polynomial_coefficient_update E i v) ω a + int_to_zmod_reduction _ (zmod_to_int_lift (c.X a)) ω with def_f_prime
  have hF' : uniform_random_variable F' := (sieve_projection_bounds.shift hF hFI (hXs Fin.val fun a => a.2.le)).1
  have key := hA _ hF hFI
  rw [← _root_.dist_smul g, smul_add_2, smul_add_2, evaluation_distance_and_column_properties.scalar_action_commutes_with_lift L hP hF' g,
      evaluation_distance_and_column_properties.scalar_action_commutes_with_lift L hP hF g,
    group_action_double_inverse] at key
  have hC : ∀ ω a, loc_rename g F' ω a = polynomial_coefficient_update E i v ω a + int_to_zmod_reduction _ (zmod_to_int_lift (loc_rename g (c.X a))) ω := fun ω a => by
    rw [← congrFun (congrFun (group_action_double_inverse g (polynomial_coefficient_update E i v)) ω) a]
    rfl
  have hAU : uniform_random_variable (polynomial_coefficient_update (fun ω a => E ω a + int_to_zmod_reduction _ (zmod_to_int_lift (c.X a)) ω) i v) :=
    evaluation_distance_and_column_properties.shift_preserves_smoothness (sieve_projection_bounds.shift hE aux_hypothesis
        (hXs Fin.val fun a => Nat.lt_succ_iff.1 a.2)).1 i v
  have hAC : ∀ a, a ≠ i → (fun ω => polynomial_coefficient_update (fun ω a => E ω a + int_to_zmod_reduction _ (zmod_to_int_lift (c.X a)) ω) i v ω a) =
      fun ω => loc_rename g F' ω a := fun a ha => funext fun ω => by
    rw [hC, hfix a ha]
    simp [polynomial_coefficient_update, ha]
  have kernel_nonzero : c.name i ≠ c.name (i + 1) := evaluation_distance_and_column_properties.distinct_names_from_growth_condition c hJ1 hq norm_inv_two_rat_le_one (by omega) i.2.le hi1
  have hind : Indep (c.X i) fun ω => (v : ℤ) * zmod_to_int_lift (c.X (i + 1)) ω :=
    sieve_projection_bounds.indep_trans_right (modular_update_probability.indep_distinct_projections kernel_nonzero) fun ω ω' e => by simp only [zmod_to_int_lift, e]
  have h_discrepancy_bound := small_v_discrepancy_bound (modular_update_probability.proj_satisfies_property (norm_inv_two_rat_le_one i) _) hind (m := v * q (i + 1)) fun ω => by
    have hlt := ZMod.val_lt (c.X (i + 1) ω)
    simp only [zmod_to_int_lift]
    push_cast
    rw [abs_of_nonneg (by positivity)]
    gcongr
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ ω, polynomial_coefficient_update (fun ω a => E ω a + int_to_zmod_reduction _ (zmod_to_int_lift (c.X a)) ω) i v ω i ≠ loc_rename g F' ω i →
      zmod_to_int_lift (shift_label (c.X i) fun ω => (v : ℤ) * zmod_to_int_lift (c.X (i + 1)) ω) ω ≠ zmod_to_int_lift (c.X i) ω + (v : ℤ) * zmod_to_int_lift
                        (c.X (i + 1)) ω := by
    intro ω kernel_nonzero heq
    apply kernel_nonzero
    rw [hC, h_g_le_x]
    have e1 : zmod_to_int_lift (c.X (i.castSucc : ℕ)) ω = zmod_to_int_lift (c.X i) ω := rfl
    have e2 : zmod_to_int_lift (c.X (i.succ : ℕ)) ω = zmod_to_int_lift (c.X (i + 1)) ω := rfl
    simp only [polynomial_coefficient_update, int_to_zmod_reduction, heq]
    push_cast
    rw [e1, e2]
    ring
  have bound : ((v : ℝ) * q (i + 1)) / q i ≤ 2 * J⁻¹ ^ 3 := by
    have h_inv_ge_one : (0 : ℝ) < q i := by
      have := norm_inv_two_rat_le_one i
      exact_mod_cast (by omega : 0 < q i)
    have integral_valued_implies_bounded_denominator := hq i i.2
    have j_squared_eq_neg_one : 0 < J := by linarith
    have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : 0 ≤ J⁻¹ := inv_nonneg.2 j_squared_eq_neg_one.le
    have inv_le_one_2 : J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hJ1.le
    have h5 : J⁻¹ ^ 5 ≤ 2 * J⁻¹ ^ 3 := by
      have := pow_le_pow_of_le_one kernel_preservation_bounded_height_polynomials_and_eigenform_exi inv_le_one_2 (by norm_num : 3 ≤ 5)
      have := pow_nonneg kernel_preservation_bounded_height_polynomials_and_eigenform_exi 3
      linarith
    have e : J⁻¹ ^ 5 * ((q (i + 1) : ℝ) * J ^ 45) = q (i + 1) * J ^ 40 := by
      field_simp
    rw [div_le_iff₀ h_inv_ge_one]
    calc (v : ℝ) * q (i + 1) ≤ q (i + 1) * J ^ 40 := by
          rw [mul_comm]
          gcongr
      _ = J⁻¹ ^ 5 * ((q (i + 1) : ℝ) * J ^ 45) := e.symm
      _ ≤ J⁻¹ ^ 5 * q i := by gcongr
      _ ≤ 2 * J⁻¹ ^ 3 * q i := by gcongr
  have hτ := (sieve_projection_bounds.prob_mono_modular_update_probability homogeneous_form_eval_diophantine_approximation_main_2).trans (h_discrepancy_bound.trans bound)
  refine (dist_triangle _ (g_interpolation_def L n (loc_rename g F') ⊞₂ g • u) _).trans ?_
  rw [add_comm δ]
  refine add_le_add ((boxop_contractive_left _ _ _).trans ((evaluation_distance_and_column_properties.distance_sum_inequality _ _ _).trans ?_)) key
  rw [Finset.sum_eq_single i (fun a _ ha => by rw [hAC a ha, dist_self]) (by simp)]
  exact evaluation_distance_and_column_properties.distance_bound_under_agreement_condition L hP hN (Nat.sub_le _ _) (evaluation_distance_and_column_properties.column_preserves_property_evaluation_distance_and_column_properties hAU i)
    (evaluation_distance_and_column_properties.column_preserves_property_evaluation_distance_and_column_properties (hF'.loc_rename g) i) hτ

end bounded_height_framework.E.lattice_approximation_construction

end

end
