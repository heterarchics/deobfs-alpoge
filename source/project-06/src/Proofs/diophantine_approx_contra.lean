module
public import Proofs.height_inequality_j_invariant
public import Proofs.modular_curve_j_invariant

@[expose] public section

open valuation_height_bounds_3 diophantine_approximation_height_bounds UpperHalfPlane Matrix Real NumberField Module
open scoped Classical

namespace modular_forms_core.J
open H

theorem diophantine_approximation_contradiction {B A p k d h ϖ l : ℝ} {E D : ℕ} (hB : 10 ^ 80 ≤ B) (e_two_arg_function : 0 ≤ A) (AB : A ≤ B) (EB : E ≤ B)
    (hp : B ^ (10 ^ 10 * (E + 4)) ≤ p) (ceiling_quotient_formula : p ^ (1 / 4 : ℝ) ≤ k) (degree_formula_local_embedding_approximation : k ^ 2 ≤ p) (hd : B ^ 3 * d ≤ k) (norm_quotient_bound : 0 < D)
    (diophantine_approx_class : D ≤ 360 * d) (h0 : 0 ≤ h) (approximation_bound_2 : 0 ≤ ϖ) (hϖ : p * ϖ ≤ 120 * d * h)
    (h1 : D ≤ p → l ≤ 10 ^ 50 * (D / k + exp (2 * (1 + log p) ^ (3 / 4 : ℝ)) / p ^ (1 / 80 : ℝ)) * (h + log p ^ 3 + ϖ) +
      10 * log p ^ 2 * (1 + ϖ)) (h2 : h ≤ 12 / 11 * (log p + 7 / 8 * h + ϖ) + A * (l + (1 + log D) ^ E) + 10 ^ 4)
    (h3 : k ^ 2 ≤ 10 ^ 50 * (D + k * √D) * (h + log p ^ 3 + ϖ) + 100 * l) : False := by
  obtain ⟨L1, t1, t2⟩ := double_iterate_power hB (by omega) (by push_cast; linarith) hp
  have sl2_triple_module_conversion : 1 ≤ B := by linarith
  have p1 := (one_le_pow₀ sl2_triple_module_conversion).trans hp
  have drop_first_var_aeval := (one_le_rpow p1 (by norm_num)).trans ceiling_quotient_formula
  have D1 : (1 : ℝ) ≤ D := Nat.one_le_cast.2 norm_quotient_bound
  have d0 : 0 < d := by linarith
  have product_manifold_block_decomposition : 1 ≤ (1 + log p) ^ (E + 4) := one_le_pow₀ (by linarith)
  have e : p ^ (1 / 80 : ℝ) = (p ^ (1 / 160 : ℝ)) ^ 2 := by rw [← rpow_mul_natCast (by linarith)]; norm_num
  have bound_on_bind_one_pow_lie_lattice_entry_bounds := (rpow_le_rpow_of_exponent_le p1 (by norm_num : (1 / 80 : ℝ) ≤ 1 / 4)).trans ceiling_quotient_formula
  rw [e] at bound_on_bind_one_pow_lie_lattice_entry_bounds h1
  generalize p ^ (1 / 160 : ℝ) = T at *
  have etale_lifting : B ≤ B ^ 2 := le_self_pow₀ sl2_triple_module_conversion two_ne_zero
  have a1 : B ^ 2 * D ≤ k := le_trans (by
    rw [pow_succ B 2, mul_assoc]; gcongr; exact diophantine_approx_class.trans (by gcongr; linarith)) hd
  have a2 : D ≤ k := (le_mul_of_one_le_left (by linarith) (by linarith)).trans a1
  have a3 : D ≤ p := a2.trans ((le_self_pow₀ drop_first_var_aeval two_ne_zero).trans degree_formula_local_embedding_approximation)
  have a_le_t_minus_invR_times_J_with_Q : B ^ 2 ≤ T := le_trans (by rw [sq]; gcongr; exact le_mul_of_one_le_right (by linarith) product_manifold_block_decomposition) t1
  have T1 : 1 ≤ T := by linarith
  have s := sq_sqrt (zero_le_one.trans drop_first_var_aeval)
  refine inequality_system_contradiction (r := √k) (D := D) hB e_two_arg_function AB L1 ((pow_le_pow_left₀ (by linarith) (by linarith) 3).trans
    (pow_le_pow_right₀ (by linarith) (by omega))) ((pow_le_pow_left₀ (by positivity)
      (add_le_add_right (log_le_log (by linarith) a3) 1) E).trans (pow_le_pow_right₀ (by linarith) (by omega)))
    (t1.trans (le_sqrt_of_sq_le bound_on_bind_one_pow_lie_lattice_entry_bounds)) h0 approximation_bound_2 (by positivity) ?_ ?_ (s.symm ▸ a2) (h1 a3) h2
    (by rwa [show 4 = 2 * 2 from rfl, pow_mul, s])
  · have exponential_size_bound : D / k ≤ 1 / B ^ 2 := by rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    have product_le_exponential : exp (2 * (1 + log p) ^ (3 / 4 : ℝ)) / T ^ 2 ≤ 1 / B ^ 2 := by
      rw [div_le_div_iff₀ (by positivity)   (by linarith), one_mul, sq T]; gcongr
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add exponential_size_bound product_le_exponential) (by norm_num))
      (by linarith)).trans ?_
    rw [show B * (10 ^ 50 * (1 / B ^ 2      + 1 / B ^ 2)) = 2 * 10 ^ 50 / B by field_simp; norm_num,
      div_le_iff₀ (by linarith)]
    linarith
  · have exponential_size_bound : B * (1 + log p) ^ (E + 4) ≤ k := (le_mul_of_one_le_left (by positivity) sl2_triple_module_conversion).trans
      (t1.trans ((le_self_pow₀ T1 two_ne_zero).trans bound_on_bind_one_pow_lie_lattice_entry_bounds))
    have product_le_exponential : 10 ^ 80 * d ≤ k := le_trans (by gcongr; exact hB.trans (le_self_pow₀ sl2_triple_module_conversion three_ne_zero)) hd
    have card_le_two_pow_threshold := mul_le_mul_of_nonneg_right product_le_exponential h0
    have complex_expression_le_bound := mul_le_mul_of_nonneg_right degree_formula_local_embedding_approximation approximation_bound_2
    refine (mul_le_mul_of_nonneg_right exponential_size_bound approximation_bound_2).trans (le_of_mul_le_mul_left ?_ (one_pos.trans_le drop_first_var_aeval))
    linarith [mul_nonneg d0.le h0]

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ} {τ : ℍ} {φ : mat2_zmod_p p}

theorem exists_index_mapping (hE : Ext) (S : good_ordinary_point ι τ φ) : ∃ j, ι j = modular_j_invariant_ratio τ := (hE K ι).2 _ fun σ h => by
  obtain ⟨P, P', M, c, rfl, a, r, -⟩ := S.fix σ h
  rw [sigma_tau_consistency r, a]

theorem index_type_constructor (hW : ultrafilter_approximation) (hE : Ext) (hS : separates_points_by_algebra_maps) (hC : frobenius_data_unitary_approximation_setup) (hA : height_bound_statement_modular_forms_core) (hI : weighted_family) {A E d : ℕ}
    (H : elliptic_curve_torsion_height.multivariate_polynomial_homogeneous A E) (h_prime_lower_bound : 37 ≤ p) (hp : (A + E + 10 ^ 80 : ℝ) ^ (10 ^ 10 * (E + 4)) ≤ p)
    (hd : (A + E + 10 ^ 80) ^ 3 * d ≤ determinant_weight φ) (hK : finrank ℚ K ≤ 60 * d) (S : good_ordinary_point ι τ φ) (ce : squarefree_det_condition p τ) {j : K}
    (hj : ι j = modular_j_invariant_ratio τ) (hϖ : p * binomial_poly_def p j ≤ finrank ℚ K * (ht j + ht j)) : False := by
  obtain ⟨P, rfl⟩ := exists_period_pair_from_c4_c6 τ
  obtain ⟨K₁, _, _, ι₁, f₁, a, ha, e₁, d₁⟩ := root_adjoins_number_field ι (a := j) three_ne_zero ((j_invariant_cubed_formula P).symm.trans hj.symm)
  obtain ⟨K₂, _, _, ι₂, f₂, b, hb, e₂, d₂⟩ := root_adjoins_number_field ι₁ (a := f₁ j - 1728) two_ne_zero
    ((j_invariant_minus_1728_formula_sl2z_counting_bounds P).symm.trans (by rw [map_sub, e₁, hj, map_ofNat]))
  obtain ⟨L, hL⟩ := greedy_fix ι₂ hE (fun σ => is_g_invariant_measurable σ P.τ φ ∧ σ P.c₄ = P.c₄ ∧ σ P.c₆ = P.c₆) (fun σ ρ u v => by
    obtain ⟨M, r, -⟩ := ((hC σ P).2 P S.cm u.2.1 u.2.2).2 p Fact.out
    obtain ⟨M', r', -⟩ := ((hC ρ P).2 P S.cm v.2.1 v.2.2).2 p Fact.out
    obtain ⟨c, k⟩ := prime_order_isomorphism_implies_condition hS S.cm u.1 r
    obtain ⟨c', k'⟩ := prime_order_isomorphism_implies_condition hS S.cm v.1 r'
    have t := isomorphism_composition r r'
    exact ⟨⟨P, P, _, c * c', rfl, rfl, t, by rw [Matrix.mul_assoc, k, Matrix.mul_smul, ← Matrix.mul_assoc, k',
      Matrix.smul_mul, smul_smul, Matrix.mul_assoc]⟩, t.1, t.2.1⟩)
    fun σ h => ⟨S.fix σ fun x => by rw [← e₁, ← e₂, h], by rw [← ha, ← e₂, h], by rw [← hb, h]⟩
  have S' : good_ordinary_point (ι₂.comp L.subtype) P.τ φ := ⟨S.cm, S.ne, S.tr, fun σ h => ((hL σ).1 h).1⟩
  obtain ⟨i, hi⟩ := exists_index_mapping hE S'
  obtain ⟨u, hu⟩ := (hE L (ι₂.comp L.subtype)).2 P.c₄ fun σ h => ((hL σ).1 h).2.1
  obtain ⟨v, boolean_component_weight⟩ := (hE L (ι₂.comp L.subtype)).2 P.c₆ fun σ h => ((hL σ).1 h).2.2
  have inj := (ι₂.comp L.subtype).injective
  have valuation_prime_not_dvd : i = u ^ 3 := inj (by rw [map_pow, hi, hu, j_invariant_cubed_formula])
  have zmod_to_int_lift : i - 1728 = v ^ 2 := inj (by rw [map_pow, map_sub, hi, boolean_component_weight, ← j_invariant_minus_1728_formula_sl2z_counting_bounds, map_ofNat])
  have e : L.subtype i = f₂.comp f₁ j := ι₂.injective (hi.trans (by rw [RingHom.comp_apply, e₂, e₁, hj]))
  rw [← (hW K₂).2.2.1 K (f₂.comp f₁), ← height_preserved_under_field_embedding (f₂.comp f₁), ← e, (hW K₂).2.2.1, height_preserved_under_field_embedding] at hϖ
  have lie_algebra_map_abbrev := LinearMap.finrank_le_finrank_of_injective (f := L.subtype.toRatAlgHom.toLinearMap) L.subtype.injective
  have p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (by omega)
  have h0 := height_nonneg_height_reduction_main_theorem i
  refine diophantine_approximation_contradiction (d := d) (k := determinant_weight φ) (le_add_of_nonneg_left (by positivity)) A.cast_nonneg
    (by rw [add_assoc]; exact le_add_of_nonneg_right (by positivity))
    (by rw [add_right_comm]; exact le_add_of_nonneg_left (by positivity)) hp
    (rpow_le_rpow_of_exponent_le p1 (by split_ifs <;> norm_num)) ?_ hd finrank_pos (by norm_cast; omega) h0
    (lower_bounds_on_x hW p 1 i).1 (hϖ.trans ?_) (fun h => hA p L _ P φ i h_prime_lower_bound hi S' ce (Nat.cast_le.1 h) hL)
    (height_j_inequality hW H (by omega) valuation_prime_not_dvd zmod_to_int_lift (valuation_prime_not_dvd ▸ pow_ne_zero _ fun z => (c4_c6_nonzero S.cm).1 (by rw [← hu, z, map_zero]))
      (sub_ne_zero.1 (zmod_to_int_lift ▸ pow_ne_zero _ fun z => (c4_c6_nonzero S.cm).2 (by rw [← boolean_component_weight, z, map_zero]))))
    (hI p L _ _ φ i h_prime_lower_bound hi S' ce)
  · rw [determinant_weight, ← rpow_mul_natCast (by positivity)]
    exact rpow_le_self_of_one_le p1 (by split_ifs <;> norm_num)
  · have : (finrank ℚ K : ℝ) ≤ 60 * d := by exact_mod_cast hK
    nlinarith

theorem main_result_under_hypotheses_diophantine_approximation_contradiction (hW : ultrafilter_approximation) (hE : Ext) (hS : separates_points_by_algebra_maps) (hC : frobenius_data_unitary_approximation_setup) (hT : elliptic_curve_reduction_property) (hM : special_inverse_set) (hD : Dual) (hP : cross_term_type)
    (hA : height_bound_statement_modular_forms_core) (hI : weighted_family) : elliptic_curve_torsion_height.lifted_basis_structure := fun A E H F _ _ W _ cm p hp => by
  have := Fact.mk hp
  have d1 : 1 ≤ finrank ℚ F := finrank_pos
  have sl2_triple_module_conversion : 1 ≤ A + E + 10 ^ 80 := by omega
  have key : ∀ n, 2 ≤ n → n ≤ 4 → (A + E + 10 ^ 80) ^ (10 ^ 10 * (E + 4)) * finrank ℚ F ^ n < p → 37 ≤ p ∧
      ∀ (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) τ (φ : mat2_zmod_p p), finrank ℚ K ≤ 60 * finrank ℚ F →
        good_ordinary_point ι τ φ → φ.det = 0 ∧ n ≠ 4 := fun n shift_two square_cubic_bound h => by
    have c := (Nat.le_mul_of_pos_right _ (by positivity)).trans h.le
    have h_prime_lower_bound : 37 ≤ p := le_trans (by omega) ((Nat.le_self_pow (by omega) _).trans c)
    refine ⟨h_prime_lower_bound, fun K _ _ ι τ ψ hK S₀ => by_contra fun z => ?_⟩
    obtain ⟨τ, φ, S, e, ce⟩ := hM p K ι τ ψ h_prime_lower_bound S₀
    have k : ∀ φ : mat2_zmod_p p, φ.det = ψ.det → (A + E + 10 ^ 80) ^ 3 * finrank ℚ F ≤ determinant_weight φ := fun φ e => by
      have : ((A + E + 10 ^ 80) ^ 3 * finrank ℚ F) ^ n ≤ p := le_trans (by
        rw [mul_pow, ← pow_mul]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right sl2_triple_module_conversion (by omega))) h.le
      refine le_of_pow_le_pow_left₀ (n := n) (by omega) (by unfold determinant_weight; positivity) 
        (le_trans (b := (p : ℝ)) (by exact_mod_cast this) ?_)
      rw [determinant_weight, ← rpow_mul_natCast (by positivity), e]
      refine self_le_rpow_of_one_le (Nat.one_le_cast.2 hp.pos) ?_
      have : (2 : ℝ) ≤ n := by exact_mod_cast shift_two
      split_ifs with y
      · rw [not_not.1 fun w => z ⟨y, w⟩]; norm_num
      · linarith
    have q := fun τ φ e => @index_type_constructor p _ K _ _ ι τ φ hW hE hS hC hA hI A E _ H h_prime_lower_bound (by exact_mod_cast c) (k φ e) hK
    obtain ⟨j, hj⟩ := exists_index_mapping hE S
    by_cases y : φ.det = 0
    · obtain ⟨τ', φ', X, S', e', h_embedding_prop_2, x, d⟩ := hD p K ι τ φ h_prime_lower_bound S y ce
      obtain ⟨j', hj'⟩ := exists_index_mapping hE S'
      rcases le_total (ht j') (ht j) with l | l
      · exact q τ φ e S ce hj (((hP p K ι τ j h_prime_lower_bound hj).2 τ' j' X hj' x d).trans (by gcongr))
      · exact q τ' φ' (e'.trans (y.symm.trans e)) S' h_embedding_prop_2 hj' (((hP p K ι τ' j' h_prime_lower_bound hj').2 τ j _ hj (relation_adjugate_swap x)
          (by simpa [det_adjugate] using d)).trans (by gcongr))
    · exact q τ φ e S ce hj (((hP p K ι τ j h_prime_lower_bound hj).1 φ S y).trans (by gcongr; linarith [height_nonneg_height_reduction_main_theorem j]))
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨h_prime_lower_bound, k⟩ := key 4 (by norm_num) le_rfl h
    obtain ⟨a, b⟩ := hT F W p h_prime_lower_bound cm
    have : elliptic_curve_torsion_height.growth_param_conditions W p := by_contra fun z =>
      let ⟨K, _, _, ι, τ, φ, u, v, _⟩ := b (.inl z); (k K ι τ φ u v).2 rfl
    exact ⟨this, a this⟩
  · obtain ⟨h_prime_lower_bound, k⟩ := key 2 le_rfl (by norm_num) h
    have := fun z => let ⟨K, _, _, ι, τ, φ, u, v, w⟩ := (hT F W p h_prime_lower_bound cm).2 z
      show elliptic_curve_torsion_height.rational_cyclic_torsion W p ∧ ¬elliptic_curve_torsion_height.modular_forms_eisenstein_galois W p from w (k K ι τ φ u v).1
    tauto

end modular_forms_core.J
