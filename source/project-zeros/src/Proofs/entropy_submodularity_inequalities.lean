module

public import Proofs.block_matrix_lattice
public import Proofs.relation_modular_law

@[expose] public section

open scoped BigOperators ENNReal
noncomputable section
namespace entropy_decomposition_determinant
namespace entropy_matrix_height_bounds
open matroid_structure_entropy_decomposition_determinant_3 matroid_structure_entropy_decomposition_determinant_4.Sub Matrix
variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
  {S₀ : A.M.Sub ι} {S' : A.M.Sub ι'} {t : Matrix Unit ι ℚ} {U U' : A.M.Sub Unit}

theorem inf_meet (h₀ : A.sub_module_closure_inductive S₀) (hU : A.sub_module_closure_inductive U) : A.sub_module_closure_inductive (S₀ ⊓ U.preimage_2 t) :=
  good_closed_under_meet h₀ (good_closed_under_matrix_preimage t hU)
theorem map_inf_pullback_eq (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (U : A.M.Sub Unit) :
    (S₀ ⊓ U.preimage_2 t).map t = U := by
  rw [sub_map_inf_comap_eq, ht, top_inf_eq]
theorem height_approximation_error (h₀ : A.sub_module_closure_inductive S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.sub_module_closure_inductive U)
    {q : ℚ} (hq : 0 < q)
    (hn : matrix_bounded_by_entropy_decomposition_determinant t q) : |d.entropy_with_trivial_index S₀ t U - (d.entropy_adjusted_by_matrix S₀ t - d.entropy_adjusted_by_matrix (add_bounded_sub_properties S₀ U) (fromCols t (q • 1)) +
      finite_strict_complete_distance.is_pow_of_succ U * Real.log q)| ≤ 3 * entropy_bound_m (2 * Fintype.card ι + 1) := by
  classical
  unfold entropy_structure.entropy_with_trivial_index
  have hq₀ := hq.ne'
  have hq' : (0 : ℝ) < q := Rat.cast_pos.2 hq
  have hc : (-q⁻¹ : ℚ) ≠ 0 := by simp [hq₀]
  set K := add_bounded_sub_properties S₀ U ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (fromCols t (q • (1 : Matrix Unit Unit ℚ))) ⊥
  have embed_torsion_mem := inf_meet (t := t) h₀ hU
  have hV₁ : ((S₀ ⊓ U.preimage_2 t).map ((-q⁻¹) • t) : A.M.Sub Unit) = U := by
    rw [map_smul_eq_map hc.isUnit, map_inf_pullback_eq ht]
  have ker : ∀ x ∈ K.1, base_tag_true A.M.W t (fun i => x (.inl i)) = -(q • fun k => x (.inr k)) :=
    fun x hx => eq_neg_of_add_eq_zero_left (by simpa [matrix_vec_mul_fromCols, matrix_vec_mul_smul] using hx.2)
  have hK₁ : (K.map (fromCols (0 : Matrix Unit ι ℚ) 1) : A.M.Sub Unit) = U := by
    refine le_antisymm ?_ fun u hu => ?_
    · rintro _ ⟨x, hx, rfl⟩
      rw [matrix_vec_mul_fromCols, zero_matrix_split_and_selection, matrix_vec_mul_one, zero_add]; exact hx.1.2
    · obtain ⟨x, hx, e⟩ : -(q • u) ∈ (S₀.map t).1 := ht ▸ mem_top_submodule_lattice_operations_2 _
      exact ⟨Sum.elim x u, ⟨⟨hx, hu⟩, mem_bot_iff_x.2 (by simp [matrix_vec_mul_fromCols, matrix_vec_mul_smul, e])⟩,
        by simp [matrix_vec_mul_fromCols]⟩
  have m₁ := distance_bound_unit_determinant d embed_torsion_mem (inf_col_submodule_preserves_property (good_closed_under_sum_type h₀ hU) _) (t := (-q⁻¹) • t)
    (t' := fromCols (0 : Matrix Unit ι ℚ) 1) (g := fromCols 1 0)
    (fun k j => by rcases j with i | _; exacts [by simpa using norm_bound_identity_matrix k i, by simp])
    (by
      rintro _ ⟨x, hx, rfl⟩
      rw [matrix_vec_mul_fromCols, matrix_vec_mul_one, zero_matrix_split_and_selection, add_zero]
      exact ⟨hx.1.1, mem_preimage_iff_x.2 (by rw [ker x hx]; exact U.1.neg_mem (U.1.smul_mem q hx.1.2))⟩)
    (fun x hx => mem_bot_iff_x.2 (by
      simp only [matrix_vec_mul_sub, tensor_action_mul, matrix_vec_mul_fromCols, matrix_vec_mul_one, zero_matrix_split_and_selection, add_zero, zero_add, matrix_vec_mul_smul]
      rw [ker x hx]; simp [smul_smul, hq₀]))
    (hK₁.trans hV₁.symm)
  have m₂ := distance_bound_unit_determinant d (inf_col_submodule_preserves_property (good_closed_under_sum_type h₀ hU) _) embed_torsion_mem (t := fromCols (0 : Matrix Unit ι ℚ) 1)
    (t' := (-q⁻¹) • t) (g := fromRows 1 ((-q⁻¹) • t))
    (fun j i => by
      rcases j with k | u
      · simpa using norm_bound_identity_matrix k i
      · simpa [abs_mul, abs_of_pos hq', inv_mul_le_iff₀ hq'] using hn u i)
    (by
      rintro _ ⟨x, hx, rfl⟩
      rw [matrix_toLin_fromRows, matrix_vec_mul_one, matrix_vec_mul_smul]
      refine ⟨⟨hx.1, U.1.smul_mem _ hx.2⟩, mem_preimage_iff_x.2 (mem_bot_iff_x.2 ?_)⟩
      rw [matrix_vec_mul_fromCols, matrix_vec_mul_smul, matrix_vec_mul_one]
      change base_tag_true A.M.W t x + q • ((-q⁻¹) • base_tag_true A.M.W t x) = 0
      rw [smul_smul, mul_neg, mul_inv_cancel₀ hq₀, neg_one_smul, add_neg_cancel])
    (fun x _ => mem_bot_iff_x.2 (by simp [Matrix.fromCols_mul_fromRows]))
    (hV₁.trans hK₁.symm)
  have char_coeff_map_range := d.height_scalar_mult_height_and_prime_bounds embed_torsion_mem t hc
  rw [map_inf_pullback_eq ht, Rat.cast_neg, Rat.cast_inv, abs_neg, abs_inv, abs_of_pos hq', Real.log_inv] at char_coeff_map_range
  have := d.column_concatenation_height_formula h₀ hU t (q • (1 : Matrix Unit Unit ℚ)) (ht ▸ le_top)
  have := nonneg_entropy_decomposition_determinant_5 (2 * Fintype.card ι + 1)
  rw [Fintype.card_sum, Fintype.card_unit] at m₁ m₂
  ring_nf at m₁ m₂ ⊢
  rw [abs_le]
  constructor <;> linarith
theorem height_sublattice_matrix_bound (h₀ : A.sub_module_closure_inductive S₀) (hS' : A.sub_module_closure_inductive S') {t' : Matrix Unit ι' ℚ}
    {g : Matrix ι ι' ℚ} {q : ℚ} (hq : q ≠ 0)
    (hg : matrix_bounded_by_entropy_decomposition_determinant g 1) (h₁ : (S'.map g : A.M.Sub ι) ≤ S₀)
    (h₂ : S' ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (t' - q • (t * g)) ⊥) :
    d.entropy_adjusted_by_matrix S' t' ≤ d.entropy_with_trivial_index S₀ t (S'.map t') + finite_strict_complete_distance.is_pow_of_succ (M := A.M) (S'.map t') * Real.log |(q : ℝ)| +
      3 * entropy_bound_m (Fintype.card ι + Fintype.card ι') := by
  unfold entropy_structure.entropy_with_trivial_index
  set V : A.M.Sub Unit := S'.map t'
  have embed_torsion_mem : A.sub_module_closure_inductive (S₀ ⊓ V.preimage_2 t) := inf_meet h₀ (good_closed_under_matrix_map t' hS')
  have e : ∀ b ∈ S'.1, base_tag_true A.M.W t' b = q • base_tag_true A.M.W t (base_tag_true A.M.W g b) := fun b hb => by
    have := mem_bot_iff_x.1 (mem_preimage_iff_x.1 (h₂ hb))
    rwa [matrix_vec_mul_sub, matrix_vec_mul_smul, tensor_action_mul, sub_eq_zero] at this
  have h₁' : (S'.map g : A.M.Sub ι) ≤ S₀ ⊓ V.preimage_2 t := by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨h₁ ⟨b, hb, rfl⟩, mem_preimage_iff_x.2 (by
      simpa [e b hb, smul_smul, hq] using V.1.smul_mem q⁻¹ ⟨b, hb, rfl⟩)⟩
  have h₂' : S' ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (t' - (q • t) * g) ⊥ := by rwa [Matrix.smul_mul]
  have h₃ : V = (S₀ ⊓ V.preimage_2 t).map (q • t) := by
    rw [map_smul_eq_map hq.isUnit, sub_map_inf_comap_eq]
    refine (inf_eq_right.2 ?_).symm
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨q • base_tag_true A.M.W g b, S₀.1.smul_mem q (h₁ ⟨b, hb, rfl⟩), by rw [map_smul, e b hb]⟩
  have m := distance_bound_unit_determinant d embed_torsion_mem hS' hg h₁' h₂' h₃
  rw [d.height_scalar_mult_height_and_prime_bounds embed_torsion_mem t hq, ← map_smul_eq_map hq.isUnit, ← h₃] at m
  linarith [nonneg_entropy_decomposition_determinant_5 (Fintype.card ι + Fintype.card ι')]

theorem join_meet_identity [DecidableEq ι] (ℓ : Nat.Primes) (X X' : A.M.Sub ι) :
    A.prime_local_relation_measure ℓ (fromCols (1 : Matrix ι ι ℤ) 1) (add_bounded_sub_properties X X') =
      (A.pl ℓ).T.rel (A.stab_preserved_under ℓ (X ⊔ X')) (A.stab_preserved_under ℓ X ⊔ A.stab_preserved_under ℓ X') := by
  have hc : matrix_map_int_to_ring ℚ (fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) =
      fromCols (1 : Matrix ι ι ℚ) (1 : Matrix ι ι ℚ) := by
    ext i (j | j) <;> simp [matrix_map_int_to_ring, Matrix.one_apply]
  unfold prime_local_relation_measure
  rw [hc, sub_map_fromCols_eq_sup, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, A.sub_module_cond, sub_map_fromCols_eq_sup, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self,
    matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]
private theorem ennreal_sum_inequality {x₁ x₂ u w v X₁ X₂ Y₂ Y₃ : ℝ≥0∞} (h₁ : x₁ + x₂ = u + w)
    (h₂ : v + u = X₁ + X₂) (h₃ : X₂ ≤ Y₃) (h₄ : w ≤ Y₂) : x₁ + x₂ + v ≤ X₁ + Y₂ + Y₃ := by
  rw [h₁, add_right_comm, add_comm u, h₂, add_right_comm]
  exact add_le_add (add_le_add le_rfl h₄) h₃
theorem submodularity_inequality_entropy_matrix_height_bounds_2 [DecidableEq ι] [DecidableEq κ] (ℓ : Nat.Primes) (s : Matrix κ ι ℤ)
    {X X' : A.M.Sub ι}
    (h : g_S_bound s (X ⊓ X') = g_S_bound s X ⊓ g_S_bound s X') :
    A.prime_local_relation_measure ℓ s X + A.prime_local_relation_measure ℓ s X' +
        A.prime_local_relation_measure ℓ (fromCols (1 : Matrix κ κ ℤ) 1) (add_bounded_sub_properties (g_S_bound s X) (g_S_bound s X')) ≤
      A.prime_local_relation_measure ℓ s (X ⊔ X') + A.prime_local_relation_measure ℓ s (X ⊓ X') +
        A.prime_local_relation_measure ℓ (fromCols (1 : Matrix ι ι ℤ) 1) (add_bounded_sub_properties X X') := by
  rw [join_meet_identity, join_meet_identity]
  unfold prime_local_relation_measure
  have hA := A.homomorphism_commutes_with_map ℓ s X
  have hB := A.homomorphism_commutes_with_map ℓ s X'
  have htop : matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_map_int_to_ring ℚ s) (X ⊔ X') = g_S_bound s X ⊔ g_S_bound s X' := matroid_structure_entropy_decomposition_determinant_4.Sub.l_modular_identity _ _ _
  have e₂ := (A.pl ℓ).T.rel_add (sub_map_mono s ((A.stab_preserved_under ℓ).monotone.le_map_sup X X'))
    (A.homomorphism_commutes_with_map ℓ s (X ⊔ X'))
  have e₃ := (A.pl ℓ).T.rel_monotone_map_le s (A.stab_preserved_under ℓ (X ⊔ X')) (A.stab_preserved_under ℓ X ⊔ A.stab_preserved_under ℓ X')
  rw [htop] at e₂
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.l_modular_identity s (A.stab_preserved_under ℓ X)] at e₂ e₃
  rw [htop]
  refine ennreal_sum_inequality ((A.pl ℓ).T.rel_modular_identity_submodule_relation_properties hA hB)
    (((A.pl ℓ).T.rel_add (sup_le_sup hA hB) ((A.stab_preserved_under ℓ).monotone.le_map_sup _ _)).symm.trans e₂)
    e₃ ?_
  rw [show matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_map_int_to_ring ℚ s) (X ⊓ X') = _ from h, submodule_map_inf]
  exact (A.pl ℓ).T.rel_antitone_right_submodule_relation_properties _ (le_inf (sub_map_mono s ((A.stab_preserved_under ℓ).monotone inf_le_left))
    (sub_map_mono s ((A.stab_preserved_under ℓ).monotone inf_le_right)))
include d in
theorem submodularity_inequality_entropy_matrix_height_bounds_3 [DecidableEq ι] [DecidableEq κ] (s : Matrix κ ι ℤ) {X X' : A.M.Sub ι}
    (hX : A.sub_module_closure_inductive X)
    (hX' : A.sub_module_closure_inductive X') (h : g_S_bound s (X ⊓ X') = g_S_bound s X ⊓ g_S_bound s X') :
    A.delta_i s X + A.delta_i s X' + ∑' ℓ : Nat.Primes, Real.log ℓ * A.prime_join_defect ℓ (g_S_bound s X) (g_S_bound s X') ≤
      A.delta_i s (X ⊔ X') + A.delta_i s (X ⊓ X') +
        ∑' ℓ : Nat.Primes, Real.log ℓ * A.prime_join_defect ℓ X X' := by
  have n₁ := d.summable s X hX
  have n₂ := d.summable s X' hX'
  have n₃ := d.summable (fromCols (1 : Matrix κ κ ℤ) (1 : Matrix κ κ ℤ)) _
    (good_closed_under_sum_type (good_closed_under_matrix_map (matrix_map_int_to_ring ℚ s) hX) (good_closed_under_matrix_map (matrix_map_int_to_ring ℚ s) hX'))
  have n₄ := d.summable s _ (good_closed_under_join hX hX')
  have h_iterate_g := d.summable s _ (good_closed_under_meet hX hX')
  have h_iterate_le_2 := d.summable (fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) _ (good_closed_under_sum_type hX hX')
  simp only [eq_identity_cols]
  unfold matroid_structure_entropy_decomposition_determinant_3.delta_i
  refine hasSum_le (fun ℓ => ?_)
    (((summable_log_primes_times n₁).hasSum.add (summable_log_primes_times n₂).hasSum).add (summable_log_primes_times n₃).hasSum)
    (((summable_log_primes_times n₄).hasSum.add (summable_log_primes_times h_iterate_g).hasSum).add (summable_log_primes_times h_iterate_le_2).hasSum)
  have r := ENNReal.toReal_mono (by simp [finite_implies_measure_finite, n₄, h_iterate_g, h_iterate_le_2]) (submodularity_inequality_entropy_matrix_height_bounds_2 ℓ s h)
  simp [ENNReal.toReal_add, finite_implies_measure_finite, n₁, n₂, n₃, n₄, h_iterate_g, h_iterate_le_2] at r
  simp only [eq_measure_toReal]
  nlinarith [mul_le_mul_of_nonneg_left r (Real.log_natCast_nonneg ℓ)]
theorem map_identity (t : Matrix κ ι ℚ) (X : A.M.Sub ι) : g_S_bound (clear_denominators_matrix t) X = X.map t := by
  have h : (product_of_denominators_entropy_decomposition_determinant t : ℚ) ≠ 0 := by exact_mod_cast (adjugate_entry_nonneg t).ne'
  rw [g_S_bound, adjugate_smul_identity, map_smul_eq_map h.isUnit]
theorem distance_degree_decomposition (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (U : A.M.Sub Unit) :
    d.entropy_with_trivial_index S₀ t U + d.deg U = d.deg (S₀ ⊓ U.preimage_2 t) - d.deg (S₀ ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t ⊥) +
      A.delta_i (clear_denominators_matrix t) (S₀ ⊓ U.preimage_2 t) - finite_strict_complete_distance.is_pow_of_succ U * Real.log (product_of_denominators_entropy_decomposition_determinant t) := by
  have h : (product_of_denominators_entropy_decomposition_determinant t : ℚ) ≠ 0 := by exact_mod_cast (adjugate_entry_nonneg t).ne'
  have existence_of_differentiable_determinant_function : psi_bot_comap (clear_denominators_matrix t) (S₀ ⊓ U.preimage_2 t) = S₀ ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t ⊥ := by
    rw [psi_bot_comap, adjugate_smul_identity, comap_smul_eq_comap h.isUnit, inf_assoc, ← sub_comap_inf,
      inf_eq_right.2 bot_le]
  unfold entropy_structure.entropy_with_trivial_index entropy_structure.entropy_adjusted_by_matrix entropy_structure.lub_value
  rw [existence_of_differentiable_determinant_function, map_identity, map_inf_pullback_eq ht]
  ring
theorem distance_degree_submodular_inequality (h₀ : A.sub_module_closure_inductive S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤)
    (hU : A.sub_module_closure_inductive U) (hU' : A.sub_module_closure_inductive U') :
    (d.entropy_with_trivial_index S₀ t U + d.deg U) + (d.entropy_with_trivial_index S₀ t U' + d.deg U') +
        ∑' ℓ : Nat.Primes, Real.log ℓ * A.prime_join_defect ℓ U U' - 4 * Fintype.card ι ≤
      (d.entropy_with_trivial_index S₀ t (U ⊔ U') + d.deg (U ⊔ U')) + (d.entropy_with_trivial_index S₀ t (U ⊓ U') + d.deg (U ⊓ U')) := by
  classical
  have h_approx_bound_28 := inf_meet (t := t) h₀ hU
  have h_bound_82 := inf_meet (t := t) h₀ hU'
  have hsup : S₀ ⊓ (U ⊔ U').preimage_2 t = (S₀ ⊓ U.preimage_2 t) ⊔ (S₀ ⊓ U'.preimage_2 t) := by
    refine le_antisymm (fun x hx => ?_)
      (_root_.sup_le (inf_le_inf_left _ (sub_comap_mono _ le_sup_left))
        (inf_le_inf_left _ (sub_comap_mono _ le_sup_right)))
    obtain ⟨u, hu, u', hu', e⟩ := Submodule.mem_sup.1 hx.2
    obtain ⟨y, hy, eval_mv_poly_map⟩ : u ∈ (S₀.map t).1 := ht ▸ mem_top_submodule_lattice_operations_2 u
    refine Submodule.mem_sup.2 ⟨y, ⟨hy, ?_⟩, x - y, ⟨S₀.1.sub_mem hx.1 hy, ?_⟩, add_sub_cancel y x⟩
    · refine mem_preimage_iff_x.2 ?_
      rw [eval_mv_poly_map]; exact hu
    · refine mem_preimage_iff_x.2 ?_
      rw [map_sub, eval_mv_poly_map, ← e, add_sub_cancel_left]; exact hu'
  have hinf : S₀ ⊓ (U ⊓ U').preimage_2 t = (S₀ ⊓ U.preimage_2 t) ⊓ (S₀ ⊓ U'.preimage_2 t) := by
    rw [sub_comap_inf, inf_inf_distrib_left]
  have iX : ∀ V, g_S_bound (clear_denominators_matrix t) (S₀ ⊓ V.preimage_2 t) = V := fun V => by rw [map_identity, map_inf_pullback_eq ht]
  have tm := submodularity_inequality_entropy_matrix_height_bounds_3 d (clear_denominators_matrix t) h_approx_bound_28 h_bound_82 (by rw [← hinf, iX, iX, iX])
  rw [iX, iX] at tm
  have sl := d.sup_subspace_bound h_approx_bound_28 h_bound_82
  have is_pow_of_succ := congrArg (· * Real.log (product_of_denominators_entropy_decomposition_determinant t)) (finite_strict_complete_distance.rank_modular_law_matroid_filtration_valuation U U')
  simp only [distance_degree_decomposition d ht, hsup, hinf]
  nlinarith
end entropy_matrix_height_bounds
end entropy_decomposition_determinant
