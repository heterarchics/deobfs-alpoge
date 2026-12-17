import Proofs.span_submodule_heights
import Proofs.pigeonhole_torsion_bounds
set_option autoImplicit false

noncomputable section
namespace theta_abelian_variety_heights.P.mollifier_structure_smooth_mollification
open Module Matrix Set
variable {ι T D Y : Type} {u v w : ι → Q}

theorem frac_ring_poly_relation_symmetric_equiv_relation_torsion_bounds (h : sieve_parameter_conditions u v) : sieve_parameter_conditions v u := h.elim fun c p => ⟨c⁻¹, inv_ne_zero p.1, by rw [p.2, inv_smul_smul₀ p.1]⟩
theorem frac_ring_poly_relation_transitive_equiv_relation_torsion_bounds (h : sieve_parameter_conditions u v) (h' : sieve_parameter_conditions v w) : sieve_parameter_conditions u w := by
  obtain ⟨c, p, rfl⟩ := h
  obtain ⟨c', q, rfl⟩ := h'
  exact ⟨c * c', mul_ne_zero p q, smul_smul _ _ _⟩
theorem equiv_relation_ring_equiv_compat (s : Q ≃+* Q) (h : sieve_parameter_conditions u v) : sieve_parameter_conditions (s ∘ u) (s ∘ v) := by
  obtain ⟨c, p, rfl⟩ := h
  exact ⟨s c, (map_ne_zero s).2 p, funext fun i => map_mul s c (v i)⟩
theorem equiv_relation_scaled_compat (h : sieve_parameter_conditions u v) : sieve_parameter_conditions (to_function w u) (to_function w v) := by
  obtain ⟨c, p, rfl⟩ := h
  exact ⟨c, p, funext fun i => mul_left_comm (w i.1) c (v i.2)⟩
theorem equiv_relation_ratio_determination {s s' : Q ≃+* Q} (h : sieve_parameter_conditions (s ∘ u) (s' ∘ u)) (i o : ι) : s (u i / u o) = s' (u i / u o) := by
  obtain ⟨c, p, e⟩ := h
  have e' : ∀ j, s (u j) = c * s' (u j) := congrFun e
  rw [map_div₀, map_div₀, e', e', mul_div_mul_left _ _ p]
variable [Fintype ι]
theorem equiv_relation_dot_product_kernel (h : sieve_parameter_conditions u v) (n : ℕ) (p : tangent_space_structure n ι) : p ⬝ᵥ product_powers n u = 0 ↔ p ⬝ᵥ product_powers n v = 0 := by
  obtain ⟨c, c0, rfl⟩ := h
  have e : product_powers n (c • v) = c ^ n • product_powers n v := funext fun j => by
    simp only [product_powers, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [e, dotProduct_smul, smul_eq_zero, or_iff_right (pow_ne_zero n c0)]
theorem zero_set_pullback_under_equiv {y y' : Y → ι → Q} (φ : Y → Y) (h : ∀ z, sieve_parameter_conditions (y' z) (y (φ z))) (n : ℕ) (A : Set Y) : orthogonal_complement_set n y' A = φ ⁻¹' orthogonal_complement_set n y (φ '' A) :=
  Set.ext fun z => forall_congr' fun p => imp_congr ((forall₂_congr fun a _ => equiv_relation_dot_product_kernel (h a) n p).trans
    (forall_mem_image (p := fun a => p ⬝ᵥ product_powers n (y a) = 0)).symm) (equiv_relation_dot_product_kernel (h z) n p)
theorem scaling_to_gamma (s : Q ≃+* Q) (w : ι → Q) (n : ℕ) (p : tangent_space_structure n (ι × ι)) : ∃ p' : tangent_space_structure n ι, ∀ u, p ⬝ᵥ product_powers n (to_function w (s ∘ u)) = s (p' ⬝ᵥ product_powers n u) := by
  classical
  refine ⟨∑ j, Pi.single (Prod.snd ∘ j) (s.symm (p j * product_powers n w (Prod.fst ∘ j))), fun u => ?_⟩
  rw [sum_dotProduct, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [single_dotProduct, map_mul, s.apply_symm_apply]
  simp only [product_powers, to_function, map_prod, Finset.prod_mul_distrib, Function.comp_apply, mul_assoc]

variable [AddCommGroup T] [AddCommGroup D] {k : irreducible_bounded_degree} {R β : ℕ} {x : T → ι → Q} {ξ : D → ι → Q} {τ : D →+ T}

theorem one_2 (torsion_vanishing_criterion_under_hypotheses : torsion_vanishing_criterion) (implies_4 : torus_fourier_theta_series) (M : height_bound_setup k R β x ξ τ) (x0 : ∀ a, x a ≠ 0) {s : Q ≃+* Q} {Z l : ℕ} {S : Set T} {t U : ℝ} (proper_subgroup_existence : bounded_torsion_finiteness x R)
    (morphism_evaluation_at_points : finrank ℚ k + 1 ≤ Z) (sum_is_type_fn : cost_structure k x S t U) (fiber_over_set : ∀ a ∈ AddSubgroup.closure S, CompatibleResidueMapClass k (x a)) (coefficient_true_branch : relation_data_fast_growing_bounds_algebraic k s (U / Z)) (pl : l.Prime) {b : T} (hb : l • b = 0)
    (hU : ((Z * l ^ (R + 1) : ℕ) : ℝ) ^ iterated_power_tower_bounded_height_finiteness 4 R * (t + 1) ≤ U) (h : ∀ n ≤ (Z * l ^ (R + 1)) ^ iterated_power_tower_bounded_height_finiteness 3 R,
      orthogonal_complement_set n (off_diag_param x s) (bound_sum_involving_T6 (AddSubgroup.closure S) b) = orthogonal_complement_set n (off_diag_param x s) (bound_sum_involving_T6 (AddSubgroup.closure S) 0)) : b = 0 := by
  classical
  have := M.fd
  have : NeZero l := ⟨pl.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Q l
  obtain ⟨P, hP, H⟩ := coefficient_true_branch
  choose! a σ h1 h2 h3 using H
  choose ρ hρ using implies_4 ι T D k R β x ξ τ M
  obtain ⟨C, c1, c2⟩ : ∃ C : Finset (T × Q), C.card ≤ l ^ (R + 1) ∧ ∀ (c : T) (γ : Q ≃+* Q), l • c = 0 → (c, γ ζ) ∈ C := by
    have e := proper_subgroup_existence.2 l pl.pos
    have f := finite_of_encard_le_coe e
    rw [f.encard_eq_coe_toFinset_card, Nat.cast_le] at e
    refine ⟨f.toFinset ×ˢ (Polynomial.nthRoots l (1 : Q)).toFinset, ?_, fun c γ z => Finset.mem_product.2 ⟨f.mem_toFinset.2 z,
      Multiset.mem_toFinset.2 ((Polynomial.mem_nthRoots pl.pos).2 (by rw [← map_pow, hζ.pow_eq_one, map_one]))⟩⟩
    rw [Finset.card_product, pow_succ]
    exact Nat.mul_le_mul e ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots l 1))
  have ex : ∀ p, ∃ r : T ≃+ T, p ∈ P → ∀ c, sieve_parameter_conditions (σ p ∘ x c) (s ∘ x (r c)) := fun p => by
    by_cases m : p ∈ P
    · refine ⟨ρ ((σ p).trans s.symm) fun z e => by rw [RingEquiv.trans_apply, h3 p m z e, s.symm_apply_apply], fun _ c => frac_ring_poly_relation_symmetric_equiv_relation_torsion_bounds (frac_ring_poly_relation_transitive_equiv_relation_torsion_bounds (equiv_relation_ring_equiv_compat s (hρ _ _ c)) ?_)⟩
      exact ⟨1, one_ne_zero, funext fun i => (s.apply_symm_apply _).trans (one_mul _).symm⟩
    · exact ⟨.refl T, fun m' => (m m').elim⟩
  choose r hr using ex
  have edge_valuation_dichotomy : (0 : ℝ) < Z := Nat.cast_pos.2 (by omega)
  obtain ⟨q, hq, P', period_matrix_col0, period_matrix_col1⟩ := pigeonhole_index_value P C (fun p => ((r p).symm b, σ p ζ)) (fun p => Real.log p) (fun p _ => c2 _ _ (by rw [← map_nsmul, hb, map_zero]))
    (div_pos (one_pos.trans_le sum_is_type_fn.2.1) edge_valuation_dichotomy) c1 hP
  obtain ⟨c, rfl⟩ := (r q).surjective b
  have hc : l • c = 0 := (r q).injective (by rw [map_nsmul, hb, map_zero])
  obtain ⟨o, ho⟩ := Function.ne_iff.1 (x0 c)
  obtain ⟨k', nat_index_eq, pair_two_eq_add, pair_three_eq_mul, pair_four_eq_neg, pair_five_eq_inv⟩ := subfield_gen (k := k) ((finite_range fun i => x c i / x c o).insert ζ) C (fun γ e => (ρ γ e c, γ ζ))
    (fun γ e => c2 _ _ (by rw [← map_nsmul, hc, map_zero])) fun γ e γ' e' z => forall_mem_insert.2 ⟨congrArg Prod.snd z, forall_mem_range.2 fun i =>
      equiv_relation_ratio_determination (frac_ring_poly_relation_transitive_equiv_relation_torsion_bounds (frac_ring_poly_relation_symmetric_equiv_relation_torsion_bounds (hρ γ e c)) (by rw [show ρ γ e c = ρ γ' e' c from congrArg Prod.fst z]; exact hρ γ' e' c)) i o⟩
  have fx : ∀ g ∈ AddSubgroup.closure S, r q g = g := fun g m => by
    obtain ⟨y, parameter_y_at_least_one, y2⟩ := fiber_over_set g m
    have e : σ q ∘ y = s ∘ y := funext fun i => h3 q hq _ (parameter_y_at_least_one i)
    have e1 := equiv_relation_ring_equiv_compat s.symm (frac_ring_poly_relation_transitive_equiv_relation_torsion_bounds (frac_ring_poly_relation_symmetric_equiv_relation_torsion_bounds (hr q hq g)) (frac_ring_poly_relation_transitive_equiv_relation_torsion_bounds (e ▸ equiv_relation_ring_equiv_compat (σ q) y2) (frac_ring_poly_relation_symmetric_equiv_relation_torsion_bounds (equiv_relation_ring_equiv_compat s y2))))
    have e2 : ∀ z : ι → Q, s.symm ∘ s ∘ z = z := fun z => funext fun i => s.symm_apply_apply _
    rw [e2, e2] at e1
    exact M.inj _ _ e1
  have im : ∀ g, (fun z : T × T => (z.1, r q z.2)) '' bound_sum_involving_T6 (AddSubgroup.closure S) g = bound_sum_involving_T6 (AddSubgroup.closure S) (r q g) := fun g =>
    (image_image _ _ _).trans (image_congr fun z m => by rw [map_add, fx z m])
  have l1 : l ≤ l ^ (R + 1) := Nat.le_self_pow (Nat.succ_ne_zero R) l
  rw [torsion_vanishing_criterion_under_hypotheses ι T D k R β x ξ τ M k' (σ q) l (Z * l ^ (R + 1)) c ζ S t U nat_index_eq pair_three_eq_mul
    ((add_le_add (pair_four_eq_neg.trans (Nat.mul_le_mul_left _ c1)) l1).trans ((Nat.succ_mul _ _).ge.trans (Nat.mul_le_mul_right _ morphism_evaluation_at_points)))
    ⟨sum_is_type_fn.1, sum_is_type_fn.2.1, fun g m => ⟨(sum_is_type_fn.2.2.1 g m).1.imp fun y e => ⟨fun i => nat_index_eq (e.1 i), e.2⟩, (sum_is_type_fn.2.2.1 g m).2⟩, sum_is_type_fn.2.2.2⟩ hU
    ⟨P', by rw [Nat.cast_mul, ← div_div]; exact period_matrix_col0, fun p m => ⟨a p (period_matrix_col1 p m).1, σ p, h1 p (period_matrix_col1 p m).1, h2 p (period_matrix_col1 p m).1, pair_five_eq_inv _ _
      (fun z e => (h3 p (period_matrix_col1 p m).1 z e).trans (h3 q hq z e).symm) (forall_mem_insert.2 ⟨congrArg Prod.snd (period_matrix_col1 p m).2, forall_mem_range.2 fun i =>
        equiv_relation_ratio_determination (frac_ring_poly_relation_transitive_equiv_relation_torsion_bounds (hr p (period_matrix_col1 p m).1 c) ?_) i o⟩)⟩⟩ pl hc hζ (pair_two_eq_add (mem_insert _ _))
    ⟨fun i => x c i / x c o, fun i => pair_two_eq_add (mem_insert_of_mem _ ⟨i, rfl⟩), x c o, ho, funext fun i => (mul_div_cancel₀ _ ho).symm⟩ fun n e => ?_, map_zero]
  · have e : (r p).symm (r q c) = (r q).symm (r q c) := congrArg Prod.fst (period_matrix_col1 p m).2
    rw [(r q).symm_apply_apply, (r p).symm_apply_eq] at e
    rw [← e]
    exact frac_ring_poly_relation_symmetric_equiv_relation_torsion_bounds (hr q hq c)
  · have f := zero_set_pullback_under_equiv (y := off_diag_param x s) (y' := off_diag_param x (σ q)) (fun z => (z.1, r q z.2)) (fun z => equiv_relation_scaled_compat (hr q hq z.2)) n
    rw [f, f, im, im, map_zero, h n e]

end theta_abelian_variety_heights.P.mollifier_structure_smooth_mollification

open theta_abelian_variety_heights theta_abelian_variety_heights.P.mollifier_structure_smooth_mollification Set in
theorem theta_abelian_variety_heights.P.psi_bot_comap (growack_function_properties_holds : theta_abelian_variety_heights.growack_function_properties) (mod : theta_abelian_variety_heights.exists_reduction_family) (orbit_set_is_closed : theta_abelian_variety_heights.transcendence_conditions) (torsion_vanishing_criterion_under_hypotheses : theta_abelian_variety_heights.torsion_vanishing_criterion) (matrix_power : theta_abelian_variety_heights.main_height_theorem_statement) (main_result_5_2 : theta_abelian_variety_heights.reduction_condition_transcendence_bounded_freeness) (prop_holds : theta_abelian_variety_heights.base_case_zero_polys) (implies_4 : theta_abelian_variety_heights.torus_fourier_theta_series) : theta_abelian_variety_heights.subgroup_is_special := by
  intro ι T D _ _ _ k R β x ξ τ M s Z S t U proper_subgroup_existence morphism_evaluation_at_points sum_is_type_fn hU coefficient_true_branch b hb _
  have := M.fd
  obtain ⟨L, G, E, approx_zero_diophantine_approximation_main_3, -⟩ := mod ι T D k R β x ξ τ M
  have thue_siegel_alternative_with_valuation_exponents := (orbit_set_is_closed ι T x L E.box_set).2 k E.closure_under_ops_3
  have fiber_over_set : ∀ a ∈ AddSubgroup.closure S, CompatibleResidueMapClass k (x a) := fun a m => by
    induction m using AddSubgroup.closure_induction with
    | mem a m => exact (sum_is_type_fn.2.2.1 a m).1
    | zero => exact approx_zero_diophantine_approximation_main_3
    | add a c _ _ p q => exact (thue_siegel_alternative_with_valuation_exponents a c p q).1
    | neg a _ p => rw [← zero_sub]; exact (thue_siegel_alternative_with_valuation_exponents 0 a approx_zero_diophantine_approximation_main_3 p).2
  obtain ⟨L', curry_pair⟩ := (matrix_power ι T x L s E.box_set).1
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : AddSubgroup (T × T), (Δ : Set (T × T)) = bound_sum_involving_T6 (AddSubgroup.closure S) 0 :=
    ⟨(AddSubgroup.closure S).map ((AddMonoidHom.id T).prod (.id T)), image_congr fun a _ => Prod.ext rfl (add_zero a).symm⟩
  choose H h1 h2 h3 using fun e => main_result_5_2 (ι × ι) (T × T) (off_diag_param x s) L' Δ e curry_pair
  have m0 : ∀ e, (0, b) ∈ H e := fun e => h2 e fun p z => hb _ p fun a m => z a (h1 e (hΔ.ge m))
  have flattening_exists : 2 ≤ Z := (Nat.succ_le_succ Module.finrank_pos).trans morphism_evaluation_at_points
  have key : ∀ l c, l.Prime → l ≤ (4 * (Z * 2 ^ (R + 1)) ^ iterated_power_tower_bounded_height_finiteness 3 R + β + 2) ^ 2 ^ Fintype.card ι → l • c = 0 → (0, c) ∈ H ((Z * l ^ (R + 1)) ^ iterated_power_tower_bounded_height_finiteness 3 R) → c = 0 :=
    fun l c pl le z m => by
      have a1 := growack_function_properties_holds.2.1 4 R
      have a2 := growack_function_properties_holds.1 4 5 R R (Nat.le_succ 4) le_rfl
      have a3 := growack_function_properties_holds.1 3 4 R R (Nat.le_succ 3) le_rfl
      have a_le_t_minus_invR_times_J_with_Q : 2 ≤ iterated_power_tower_bounded_height_finiteness 4 R := ((by decide : 2 ≤ 65536).trans (Nat.le_add_left _ R)).trans a1
      have iterated_double_bound_ackermann_five : 2 ^ R ≤ iterated_power_tower_bounded_height_finiteness 5 R := ((Nat.pow_le_pow_left a_le_t_minus_invR_times_J_with_Q R).trans (Nat.pow_le_pow_right (two_pos.trans_le a_le_t_minus_invR_times_J_with_Q) ((Nat.le_add_right R _).trans a1))).trans
        (up a_le_t_minus_invR_times_J_with_Q (growack_function_properties_holds.2.2.1 4 R _ le_rfl))
      have iterate_ack_four_le_ack_six := le_of_le_default flattening_exists M.le.1 (((Nat.add_le_add_left (by decide : 9 ≤ 65536) R).trans a1).trans a2) (a3.trans a2) a2 iterated_double_bound_ackermann_five
        (up (a_le_t_minus_invR_times_J_with_Q.trans a2) (growack_function_properties_holds.2.2.1 5 R _ le_rfl)) le
      refine mollifier_structure_smooth_mollification.one_2 torsion_vanishing_criterion_under_hypotheses implies_4 M E.box_set.ne proper_subgroup_existence morphism_evaluation_at_points sum_is_type_fn fiber_over_set coefficient_true_branch pl z (le_trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg sum_is_type_fn.1 zero_le_one)) hU) fun n e => ?_
      · rw [← Nat.cast_pow, ← Nat.cast_pow]
        exact Nat.cast_le.2 iterate_ack_four_le_ack_six
      · have f := h3 _ _ m n e
        rw [hΔ, show (· + ((0 : T), c)) '' bound_sum_involving_T6 (AddSubgroup.closure S) 0 = bound_sum_involving_T6 (AddSubgroup.closure S) c from
          (image_image _ _ _).trans (image_congr fun a _ => Prod.ext (add_zero a) (congrArg (· + c) (add_zero a)))] at f
        exact f
  have hk : ∀ A : AddSubgroup (T × T), ∃ K : AddSubgroup T, ∀ c, c ∈ K ↔ (0, c) ∈ A := fun A => ⟨A.comap (AddMonoidHom.inr T T), fun _ => Iff.rfl⟩
  generalize iterated_power_tower_bounded_height_finiteness 3 R = bound_on_bind_one_pow_height_bound_parameters at key
  obtain ⟨K, hK⟩ := hk (H ((Z * 2 ^ (R + 1)) ^ bound_on_bind_one_pow_height_bound_parameters))
  have large_bound_formula : orthogonal_complement_set (4 * (Z * 2 ^ (R + 1)) ^ bound_on_bind_one_pow_height_bound_parameters) x K ⊆ K := fun c m => (hK c).2 (h2 _ fun p z => by
    obtain ⟨p', e⟩ := scaling_to_gamma s (x 0) _ p
    exact (e (x c)).trans ((map_eq_zero s).2 (m p' fun a u => (map_eq_zero s).1 ((e (x a)).symm.trans (z (0, a) ((hK a).1 u))))))
  have exponential_growth_bound_height_bound_thue_siegel := proper_subgroup_existence.1 K (fun c m => large_bound_formula (m _)) fun c m z => key 2 c Nat.prime_two
    ((Nat.le_add_left 2 _).trans (Nat.le_self_pow (pow_ne_zero _ two_ne_zero) _)) z ((hK c).1 m)
  by_contra index_three
  obtain ⟨l, n, pl, le, z, nz⟩ := from_2 (prop_holds ι T x β _ K E.box_set.ne M.inj M.cut large_bound_formula exponential_growth_bound_height_bound_thue_siegel) ((hK b).2 (m0 _)) index_three
  refine nz (key l _ pl le z ?_)
  have := nsmul_mem (m0 ((Z * l ^ (R + 1)) ^ bound_on_bind_one_pow_height_bound_parameters)) n
  rwa [Prod.smul_mk, smul_zero] at this
