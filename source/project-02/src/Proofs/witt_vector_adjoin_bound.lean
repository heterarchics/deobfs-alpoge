module
public import Proofs.height_bound_derivatives
public import Proofs.subalgebra_integrality_bounds
public import Proofs.jacobian_derivation_vanishing
import Proofs.height_integrality_etale

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivations_and_power_series_independence
open NumberField Height Module MvPolynomial

namespace algebraic_independence_bounding
open bounded_height_framework.V.algebraic_independence_bounding bounded_dependence_predicates

variable {r : ℕ} {B : Finset (Fin (r + 1))}

section Integral

variable {G : ℕ → ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {μ : MvPolynomial Unit ℤ}
  {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ} {F : Type} [Field F] [Algebra k F]
  {z : Fin (r + 1) → F} {o : Fin (r + 1)} {m₀ : ℕ} (group_action_orbit_separation : approximation_data_structure_extension_existence_and_growth_bounds G θ ρ μ qs e z o B m₀)

private theorem integrality_bound_via_determinants {G : ℕ → ℕ} (hint : has_nat_size.Integral G) (E : alg_indep_data_algebraic_independence_bounding)
    (g : ℕ) {γ κ : Type} [Fintype γ] [Fintype κ] (c : γ → E.K) (a : κ → E.K) (hc : E.good_tuple_structure_truncated_gauge_approximation g c)
    (ha : E.good_tuple_structure_truncated_gauge_approximation g a) (hcard : Fintype.card κ + 1 ≤ g) {n' g' : ℕ} (hn' : 0 < n')
    (D : Basis (Fin n') E.K (Derivation ℚ E.K E.K))
    (hK : ∀ x : E.K, ∃ p ∈ Algebra.adjoin (gen c) (Set.range a),
      ∃ q ∈ Algebra.adjoin (gen c) (Set.range a), x = p / q)
    (w : Fin g' → Fin n' → E.K) (s f : E.K)
    (hw : ∀ j, w j ∈ Submodule.span (Algebra.adjoin (gen c) (Set.range a))
      {y | ∃ u ∈ Algebra.adjoin (gen c) (Set.range a), y = fun i => D i u})
    (hs : s ∈ Algebra.adjoin (gen c) (Set.range a)) (hs0 : s ≠ 0) (rational_in_zmultiples_implies_zero : f ≠ 0)
    (det_bound_divisibility : ∀ I : Fin n' → Fin g',
      (Matrix.of fun i => w (I i)).det / f ∈ Algebra.adjoin (gen c) (Set.range a))
    (bilinear_sum_eq : ∀ (J : Fin n' → Fin g') (i₀ : Fin n'),
      (Matrix.updateRow (Matrix.of fun i => w (J i)) i₀ fun i => D i s / s).det / f ∈
        Algebra.adjoin (gen c) (Set.range a))
    (log_height_upper_bound_height_bounds_and_monotonicity : bounded_dependence_with_constant g E.y s⁻¹)
    (hyz : ∀ I : Fin n' → Fin g', bounded_dependence_with_constant g E.y ((Matrix.of fun i => w (I i)).det / f)⁻¹)
    (I₀ : Fin n' → Fin g') :
    ∃ N : ℕ, N ≤ G g ∧ ∀ I : Fin n' → Fin g',
      IsIntegral (Algebra.adjoin (gen c) (Set.range a))
        (((Matrix.of fun i => w (I i)).det / f) ^ N / s) := by
  obtain ⟨n, rfl⟩ : ∃ n, n' = n + 1 := ⟨n' - 1, by omega⟩
  refine (bounded_integral_power_exists hint E g c a hc ha hcard D hK w s f hw hs hs0 rational_in_zmultiples_implies_zero det_bound_divisibility
    (fun J => ?_) log_height_upper_bound_height_bounds_and_monotonicity hyz).imp fun N h => ⟨h.2.1, h.2.2⟩
  convert bilinear_sum_eq (Fin.cons (I₀ 0) J) 0 using 3
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [Matrix.updateRow_apply, Fin.succ_ne_zero]

def approximation_data_structure_extension_existence_and_growth_bounds.constant_field_element : Unit → group_action_orbit_separation.Z.K := fun _ => group_action_orbit_separation.w variable_index_type_extension_existence_and_growth_bounds.root_element

open Classical in
def approximation_data_structure_extension_existence_and_growth_bounds.sum_elim_field_map (ω : gluing_data ρ) (b : B) (f₀ : group_action_orbit_separation.Z.K) :
    Fin (r + 1) ⊕ (group_action_orbit_separation.Z.candidate_roots_set (number_field_embedding_matrix group_action_orbit_separation.Z ω) (aeval group_action_orbit_separation.Z.ξ (eval_poly_ring_hom θ qs)) e b) →
      group_action_orbit_separation.Z.K :=
  Sum.elim (fun l => group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension l b)) fun f => f / f₀

theorem approximation_data_structure_extension_existence_and_growth_bounds.adjoin_contains_algebra_map (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (c : k) :
    algebraMap k group_action_orbit_separation.Z.K c ∈ gen group_action_orbit_separation.constant_field_element := by
  have h : c ∈ IntermediateField.adjoin ℚ {θ} := hθ ▸ IntermediateField.mem_top
  have h2 : (algebraMap k group_action_orbit_separation.Z.K).toRatAlgHom c ∈
      (IntermediateField.adjoin ℚ {θ}).map (algebraMap k group_action_orbit_separation.Z.K).toRatAlgHom :=
    ⟨c, h, rfl⟩
  rw [IntermediateField.adjoin_map, Set.image_singleton] at h2
  have hr : Set.range group_action_orbit_separation.constant_field_element = {algebraMap k group_action_orbit_separation.Z.K θ} := by
    ext
    simp [approximation_data_structure_extension_existence_and_growth_bounds.constant_field_element, group_action_orbit_separation.sq_norm_eq, eq_comm]
  rw [gen, hr]
  simpa using h2

theorem approximation_data_structure_extension_existence_and_growth_bounds.aeval_zero_implies_algebraic {a : group_action_orbit_separation.Z.K} (ha : a ∈ gen group_action_orbit_separation.constant_field_element) :
    ∃ c : k, algebraMap k group_action_orbit_separation.Z.K c = a := by
  have hle : gen group_action_orbit_separation.constant_field_element ≤ (algebraMap k group_action_orbit_separation.Z.K).toRatAlgHom.fieldRange := by
    rw [gen, IntermediateField.adjoin_le_iff]
    rintro _ ⟨u, rfl⟩
    exact ⟨θ, by simp [approximation_data_structure_extension_existence_and_growth_bounds.constant_field_element, group_action_orbit_separation.sq_norm_eq]⟩
  exact hle ha

theorem approximation_data_structure_extension_existence_and_growth_bounds.subalgebra_inclusion (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (ω : gluing_data ρ) (b : B)
    (f₀ : group_action_orbit_separation.Z.K) {x : group_action_orbit_separation.Z.K} (hx : x ∈ group_action_orbit_separation.Z.local_deriv_bound b) :
    x ∈ Algebra.adjoin (gen group_action_orbit_separation.constant_field_element) (Set.range (group_action_orbit_separation.sum_elim_field_map ω b f₀)) := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    have h : group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension l b) = group_action_orbit_separation.Z.ξ l / group_action_orbit_separation.Z.ξ b := by
      rw [eq_div_iff (group_action_orbit_separation.xi_nonzero b), group_action_orbit_separation.shift_multiplication_identity]
    exact Algebra.subset_adjoin ⟨Sum.inl l, by simp [approximation_data_structure_extension_existence_and_growth_bounds.sum_elim_field_map, h]⟩
  | algebraMap c =>
    exact Subalgebra.algebraMap_mem _ (⟨_, group_action_orbit_separation.adjoin_contains_algebra_map hθ c⟩ : gen group_action_orbit_separation.constant_field_element)
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem approximation_data_structure_extension_existence_and_growth_bounds.vector_in_span_of_adjoin (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (ω : gluing_data ρ)
    (b : B) (f₀ : group_action_orbit_separation.Z.K) {v : Fin group_action_orbit_separation.Z.n → group_action_orbit_separation.Z.K} (frame_derivative_formula : v ∈ group_action_orbit_separation.Z.special_subalgebra b) :
    v ∈ Submodule.span (Algebra.adjoin (gen group_action_orbit_separation.constant_field_element) (Set.range (group_action_orbit_separation.sum_elim_field_map ω b f₀)))
      {y | ∃ u ∈ Algebra.adjoin (gen group_action_orbit_separation.constant_field_element) (Set.range (group_action_orbit_separation.sum_elim_field_map ω b f₀)),
        y = fun i => group_action_orbit_separation.Z.D i u} := by
  induction frame_derivative_formula using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    exact Submodule.subset_span ⟨u, group_action_orbit_separation.subalgebra_inclusion hθ ω b f₀ hu, rfl⟩
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul c x _ hx =>
    exact Submodule.smul_mem _ (⟨c, group_action_orbit_separation.subalgebra_inclusion hθ ω b f₀ c.2⟩ :
      Algebra.adjoin (gen group_action_orbit_separation.constant_field_element) (Set.range (group_action_orbit_separation.sum_elim_field_map ω b f₀))) hx

open Classical in
theorem approximation_data_structure_extension_existence_and_growth_bounds.cardinality_bound_iterated (hG : good_function_structure_probabilistic_independence_bounds G) (hr : r + 1 ≤ group_action_orbit_separation.m) {ω : gluing_data ρ}
    (h_remainder_21 : ω.g ≤ group_action_orbit_separation.m) (t : group_action_orbit_separation.Z.K) (b : Fin (r + 1)) :
    (group_action_orbit_separation.Z.candidate_roots_set (number_field_embedding_matrix group_action_orbit_separation.Z ω) t e b).card ≤ G^[3] group_action_orbit_separation.m := by
  have hn : group_action_orbit_separation.Z.n ≤ group_action_orbit_separation.m := (Nat.le_succ_of_le group_action_orbit_separation.n_le_g).trans hr
  have h1 : ω.g ^ group_action_orbit_separation.Z.n ≤ G^[1] group_action_orbit_separation.m := hG.two_pow_q_le_C (i := 0) h_remainder_21 hn
  have h2 : ω.g ^ group_action_orbit_separation.Z.n * group_action_orbit_separation.Z.n ≤ G^[2] group_action_orbit_separation.m := hG.entropy_subadditive h1 (hG.up (i := 0) hn (by norm_num))
  have h3 := hG.c_plus_8_le_C (hG.up h1 (by norm_num : 1 ≤ 2)) h2
  refine (Finset.card_union_le _ _).trans (le_trans ?_ h3)
  refine Nat.add_le_add (Finset.card_image_le.trans ?_) (Finset.card_image_le.trans ?_) <;> simp

theorem approximation_data_structure_extension_existence_and_growth_bounds.generator_satisfies_property_at_iterate (hG : good_function_structure_probabilistic_independence_bounds G) (hr : r + 1 ≤ group_action_orbit_separation.m) :
    group_action_orbit_separation.cone_mk.good_tuple_structure_truncated_gauge_approximation (G^[5] group_action_orbit_separation.m) group_action_orbit_separation.constant_field_element :=
  ⟨(Nat.le_succ_of_le group_action_orbit_separation.card_fintype_le_r).trans (hr.trans (hG.le_iterate_self 5 _)),
    Fintype.card_unit.trans_le (le_trans (by omega) (hr.trans (hG.le_iterate_self 5 _))),
    fun _ => bounded_dependence_with_constant.mono (hG.lift_iterate_monotone (i := 1) (by norm_num) le_rfl) (group_action_orbit_separation.size _)⟩

open Classical in
theorem approximation_data_structure_extension_existence_and_growth_bounds.joint_bound_and_cardinality_inequality (hG : good_function_structure_probabilistic_independence_bounds G) (h_closed_bound : has_nat_size.entropy_admissibility G) (hr : r + 1 ≤ group_action_orbit_separation.m)
    {ω : gluing_data ρ} {g : ℕ} (hg : g ≤ G group_action_orbit_separation.m) (h_remainder_21 : ω.g ≤ group_action_orbit_separation.m)
    (hc : ∀ a b l, ∃ q, bounded_height_number_field_structure g q ∧ eval_poly_ring_hom θ q = ω.c a b l)
    (hs : (eval_poly_ring_hom θ qs).IsHomogeneous e) (log_height_upper_bound_height_bounds_and_monotonicity : aeval z (eval_poly_ring_hom θ qs) ≠ 0)
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (b : B) {f₀ : group_action_orbit_separation.Z.K}
    (hf₀ : f₀ ∈ group_action_orbit_separation.Z.candidate_roots_set (number_field_embedding_matrix group_action_orbit_separation.Z ω) (aeval group_action_orbit_separation.Z.ξ (eval_poly_ring_hom θ qs)) e b)
    (rational_in_zmultiples_implies_zero : f₀ ≠ 0) :
    group_action_orbit_separation.cone_mk.good_tuple_structure_truncated_gauge_approximation (G^[5] group_action_orbit_separation.m) (group_action_orbit_separation.sum_elim_field_map ω b f₀) ∧
      Fintype.card (Fin (r + 1) ⊕
        (group_action_orbit_separation.Z.candidate_roots_set (number_field_embedding_matrix group_action_orbit_separation.Z ω) (aeval group_action_orbit_separation.Z.ξ (eval_poly_ring_hom θ qs)) e b)) + 1 ≤
        G^[5] group_action_orbit_separation.m := by
  have one_minus_s_sq : 1 ≤ G^[4] group_action_orbit_separation.m := le_trans (by omega) (hr.trans (hG.le_iterate_self 4 _))
  have hcard : Fintype.card (Fin (r + 1) ⊕
      (group_action_orbit_separation.Z.candidate_roots_set (number_field_embedding_matrix group_action_orbit_separation.Z ω) (aeval group_action_orbit_separation.Z.ξ (eval_poly_ring_hom θ qs)) e b)) + 1 ≤
      G^[5] group_action_orbit_separation.m := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    have h3 := group_action_orbit_separation.cardinality_bound_iterated hG hr h_remainder_21 (aeval group_action_orbit_separation.Z.ξ (eval_poly_ring_hom θ qs)) b
    have h4 : r + 1 + 1 ≤ G^[3] group_action_orbit_separation.m :=
      (Nat.add_le_add_right hr 1).trans ((by omega : group_action_orbit_separation.m + 1 ≤ group_action_orbit_separation.m + 2).trans
        ((hG.grows_at_least_b_plus_two _).trans (hG.lift_iterate_monotone (i := 1) (by norm_num) le_rfl)))
    have h5 := hG.c_plus_8_le_C h4 h3
    exact (by omega : r + 1 + _ + 1 ≤ r + 1 + 1 + _).trans
      (h5.trans (hG.lift_iterate_monotone (by norm_num) le_rfl))
  refine ⟨⟨(Nat.le_succ_of_le group_action_orbit_separation.card_fintype_le_r).trans (hr.trans (hG.le_iterate_self 5 _)),
    (Nat.le_succ _).trans hcard, ?_⟩, hcard⟩
  rintro (l | ⟨f, hf⟩)
  · exact bounded_dependence_with_constant.mono (hG.lift_iterate_monotone (i := 1) (by norm_num) le_rfl) (group_action_orbit_separation.size _)
  · exact ratio_of_growing_elements h_closed_bound _ one_minus_s_sq (group_action_orbit_separation.height_bound_for_elements hG h_closed_bound hr hg hc hs log_height_upper_bound_height_bounds_and_monotonicity hB b hf)
      (group_action_orbit_separation.height_bound_for_elements hG h_closed_bound hr hg hc hs log_height_upper_bound_height_bounds_and_monotonicity hB b hf₀) rational_in_zmultiples_implies_zero

open Classical in
theorem approximation_data_structure_extension_existence_and_growth_bounds.integrality_of_quotient_power (hG : good_function_structure_probabilistic_independence_bounds G) (h_closed_bound : has_nat_size.entropy_admissibility G) (hr : r + 1 ≤ group_action_orbit_separation.m)
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {deg : ι → ℕ}
    (hρ : ∀ i, (ρ i).IsHomogeneous (deg i)) {ω : gluing_data ρ} {g : ℕ} (hg : g ≤ G group_action_orbit_separation.m)
    (h_remainder_21 : ω.g ≤ group_action_orbit_separation.m) (hc : ∀ a b l, ∃ q, bounded_height_number_field_structure g q ∧ eval_poly_ring_hom θ q = ω.c a b l)
    (hs : (eval_poly_ring_hom θ qs).IsHomogeneous e) (log_height_upper_bound_height_bounds_and_monotonicity : aeval z (eval_poly_ring_hom θ qs) ≠ 0)
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (b : B) {f₀ : group_action_orbit_separation.Z.K}
    (hf₀ : f₀ ∈ group_action_orbit_separation.Z.candidate_roots_set (number_field_embedding_matrix group_action_orbit_separation.Z ω) (aeval group_action_orbit_separation.Z.ξ (eval_poly_ring_hom θ qs)) e b)
    (rational_in_zmultiples_implies_zero : f₀ ≠ 0) (I : Fin group_action_orbit_separation.Z.n → Fin ω.g) :
    IsIntegral (Algebra.adjoin (gen group_action_orbit_separation.constant_field_element) (Set.range (group_action_orbit_separation.sum_elim_field_map ω b f₀)))
      ((group_action_orbit_separation.Z.reindexed_matrix_det (number_field_embedding_matrix group_action_orbit_separation.Z ω) I / f₀) ^ (G^[6] group_action_orbit_separation.m) / group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent b)) := by
  set A := Algebra.adjoin (gen group_action_orbit_separation.constant_field_element) (Set.range (group_action_orbit_separation.sum_elim_field_map ω b f₀))
  set s := group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent b)
  set t := aeval group_action_orbit_separation.Z.ξ (eval_poly_ring_hom θ qs)
  have hs0 : s ≠ 0 := group_action_orbit_separation.weight_nonzero_on_B hs log_height_upper_bound_height_bounds_and_monotonicity hB b
  have hsub : ∀ f ∈ group_action_orbit_separation.Z.candidate_roots_set (number_field_embedding_matrix group_action_orbit_separation.Z ω) t e b, f / f₀ ∈ A :=
    fun f hf => Algebra.subset_adjoin ⟨Sum.inr ⟨f, hf⟩, rfl⟩
  have h_det_formula : ∀ I, group_action_orbit_separation.Z.reindexed_matrix_det (number_field_embedding_matrix group_action_orbit_separation.Z ω) I ∈ group_action_orbit_separation.Z.candidate_roots_set (number_field_embedding_matrix group_action_orbit_separation.Z ω) t e b :=
    fun I => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ I))
  suffices h : ∃ N ≤ G^[6] group_action_orbit_separation.m, IsIntegral A ((group_action_orbit_separation.Z.reindexed_matrix_det (number_field_embedding_matrix group_action_orbit_separation.Z ω) I / f₀) ^ N / s) by
    obtain ⟨N, hN, hint⟩ := h
    rw [show G^[6] group_action_orbit_separation.m = (G^[6] group_action_orbit_separation.m - N) + N by omega, pow_add, mul_div_assoc]
    exact ((isIntegral_algebraMap (R := A) (x := ⟨_, hsub _ (h_det_formula I)⟩)).pow _).mul hint
  by_cases hn : group_action_orbit_separation.Z.n = 0
  · exact ⟨0, Nat.zero_le _, (group_action_orbit_separation.Z.algebraic_when_n_zero hn _).isIntegral.tower_top⟩
  have h_max_lt_chain : group_action_orbit_separation.m ≤ G^[5] group_action_orbit_separation.m := hG.le_iterate_self 5 _
  have one_minus_s_sq : 1 ≤ G^[4] group_action_orbit_separation.m := le_trans (by omega) (hr.trans (hG.le_iterate_self 4 _))
  have hsize := fun {f} (hf : f ∈ group_action_orbit_separation.Z.candidate_roots_set (number_field_embedding_matrix group_action_orbit_separation.Z ω) t e b) =>
    group_action_orbit_separation.height_bound_for_elements hG h_closed_bound hr hg hc hs log_height_upper_bound_height_bounds_and_monotonicity hB b hf
  obtain ⟨orbit_bound_val, hcard⟩ := group_action_orbit_separation.joint_bound_and_cardinality_inequality hG h_closed_bound hr hg h_remainder_21 hc hs log_height_upper_bound_height_bounds_and_monotonicity hB b hf₀ rational_in_zmultiples_implies_zero
  have h_generator_property := group_action_orbit_separation.generator_satisfies_property_at_iterate hG hr
  have hK : ∀ x : group_action_orbit_separation.Z.K, ∃ p ∈ A, ∃ q ∈ A, x = p / q := fun x => by
    obtain ⟨p, hp, q, hq, rfl⟩ := group_action_orbit_separation.Z.element_is_ratio b (group_action_orbit_separation.xi_nonzero b) x
    exact ⟨p, group_action_orbit_separation.subalgebra_inclusion hθ ω b f₀ hp, q, group_action_orbit_separation.subalgebra_inclusion hθ ω b f₀ hq, rfl⟩
  have hw : ∀ j, number_field_embedding_matrix group_action_orbit_separation.Z ω j ∈ Submodule.span A {y | ∃ u ∈ A, y = fun i => group_action_orbit_separation.Z.D i u} :=
    fun j => group_action_orbit_separation.vector_in_span_of_adjoin hθ ω b f₀
      ((jacobian_nondegeneracy_property_holds k r ι ρ deg hρ ω group_action_orbit_separation.Z group_action_orbit_separation.eqns).1 j b (group_action_orbit_separation.xi_nonzero b))
  have hsA : s ∈ A := by
    have h := group_action_orbit_separation.Z.aeval_divide_homogeneous _ hs b (group_action_orbit_separation.xi_nonzero b)
    rw [← group_action_orbit_separation.power_evaluation_identity b, mul_div_cancel_right₀ _ (pow_ne_zero _ (group_action_orbit_separation.xi_nonzero b))] at h
    exact group_action_orbit_separation.subalgebra_inclusion hθ ω b f₀ h.2
  have bilinear_sum_eq : ∀ (J : Fin group_action_orbit_separation.Z.n → Fin ω.g) (i₀ : Fin group_action_orbit_separation.Z.n),
      (Matrix.updateRow (Matrix.of fun i => number_field_embedding_matrix group_action_orbit_separation.Z ω (J i)) i₀
        fun i => group_action_orbit_separation.Z.D i s / s).det / f₀ ∈ A := by
    intro J i₀
    have hd : (fun i => group_action_orbit_separation.Z.D i s / s) = group_action_orbit_separation.Z.scaled_w_function t e b :=
      funext fun i => (group_action_orbit_separation.derivative_evaluation_formula_extension_existence_and_growth_bounds b i).symm
    have hm : group_action_orbit_separation.Z.updated_row_determinant (number_field_embedding_matrix group_action_orbit_separation.Z ω) (group_action_orbit_separation.Z.scaled_w_function t e b) J i₀ ∈
        group_action_orbit_separation.Z.candidate_roots_set (number_field_embedding_matrix group_action_orbit_separation.Z ω) t e b :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(J, i₀), Finset.mem_univ _, rfl⟩)
    rw [hd]
    exact hsub _ hm
  have bounded_dependence_21 : bounded_dependence_with_constant (G^[5] group_action_orbit_separation.m) group_action_orbit_separation.cone_mk.y s⁻¹ :=
    bounded_dependence_with_constant.mono (hG.lift_iterate_monotone (i := 2) (j := 5) (by norm_num) le_rfl)
      (h_closed_bound.height_closed_under_ring_ops.one_inv_x (group_action_orbit_separation.size _))
  have hyz : ∀ I, bounded_dependence_with_constant (G^[5] group_action_orbit_separation.m) group_action_orbit_separation.cone_mk.y (group_action_orbit_separation.Z.reindexed_matrix_det (number_field_embedding_matrix group_action_orbit_separation.Z ω) I / f₀)⁻¹ := by
    intro I
    rw [inv_div]
    by_cases h0 : group_action_orbit_separation.Z.reindexed_matrix_det (number_field_embedding_matrix group_action_orbit_separation.Z ω) I = 0
    · rw [h0, div_zero]
      exact bounded_dependence_with_constant.mono (le_trans (by omega : 2 ≤ group_action_orbit_separation.m + 2) ((hG.grows_at_least_b_plus_two _).trans
        (hG.lift_iterate_monotone (i := 1) (j := 5) (by norm_num) le_rfl)))
        (zero_one_in_set _ (Or.inl rfl))
    · exact ratio_of_growing_elements h_closed_bound _ one_minus_s_sq (hsize hf₀) (hsize (h_det_formula I)) h0
  obtain ⟨N, hN, hint⟩ := integrality_bound_via_determinants h_closed_bound.to_function_integral group_action_orbit_separation.cone_mk
    (G^[5] group_action_orbit_separation.m) group_action_orbit_separation.constant_field_element (group_action_orbit_separation.sum_elim_field_map ω b f₀) h_generator_property orbit_bound_val hcard (Nat.pos_of_ne_zero hn)
    group_action_orbit_separation.Z.D hK (number_field_embedding_matrix group_action_orbit_separation.Z ω) s f₀ hw hsA hs0 rational_in_zmultiples_implies_zero (fun I => hsub _ (h_det_formula I)) bilinear_sum_eq bounded_dependence_21
    hyz I
  exact ⟨N, hN, hint I⟩

end Integral

end algebraic_independence_bounding

end valuation_height_bounds_3.derivations_and_power_series_independence
