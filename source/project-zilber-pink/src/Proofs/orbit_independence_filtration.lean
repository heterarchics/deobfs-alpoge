import Proofs.homogeneous_vanishing_orbit

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.orbit_independence_and_filtration
open MvPolynomial hiding funext
open matrix_quadratic_form_bounds.F independence_nonvanishing_properties structure_equiv_lift
open scaled_convexity_bound (sub_2 filtration_combination_bound ev m_le_mprime)

variable {G A ι : Type} [Group G] [MulAction G A] [Fintype ι] {T : structure_equiv_lift G A} {z : A → ι → ℂ} {a b N r k w n e c : ℕ} {g : G}
  {W W' B Y : Set A}
theorem linear_independence_transfer_orbit_independence_and_filtration {τ : Type} {s s' : A → τ → ℂ} (h : algebraically_independent_homogeneous W s) (l : ∀ y ∈ W, ∃ y' ∈ W', ∃ c : ℂ, s y = c • s' y') : algebraically_independent_homogeneous W' s' :=
  fun j P p q => h j P p fun y m => by
    obtain ⟨y', m', c, e⟩ := l y m
    rw [e]; exact (etale_subring_valuation.scaled_matrix p c _).trans (mul_eq_zero_of_right _ (q y' m'))
def finite_generation_bound (z : A → ι → ℂ) (W : Set A) (n : ℕ) : Prop := ∃ I : Fin n → ι, algebraically_independent_homogeneous W fun y => z y ∘ I
theorem finite_generation_bound.mono (h : finite_generation_bound z W n) (l : W ⊆ W') : finite_generation_bound z W' n := h.imp fun _ p => linear_independence_transfer_orbit_independence_and_filtration p fun y m => ⟨y, l m, 1, (one_smul _ _).symm⟩
theorem map_submodule_by_linear (l : g ∈ T.structure_factorization_bound r) (e : a + 2 * r ≤ b) (h : ∀ x ∈ B, g • x ∈ galois_span (T.Γ a) Y) : ∀ x ∈ galois_span (T.Γ b) B, g • x ∈ galois_span (T.Γ a) Y := by
  rintro _ ⟨γ, p, x, m, rfl⟩
  simpa [mul_smul] using orbit_invariant (T.matrix_conjugate r a b e g l γ p) (h x m)
theorem subgroup_existence_from_stabilizer (s : T.compatible_subring_structure a W) (l : B ⊆ W) (extract_witness_from_existential_bounded_field_degree_framework : ∀ α : G, (∀ x ∈ B, α • x ∈ W) → α ∈ T.structure_factorization_bound r) : ∃ H : Subgroup G,
    (∀ α : G, (∀ x ∈ B, α • x ∈ galois_span (T.Γ (a + 2 * r)) B) → α ∈ H) ∧ ∀ h ∈ H, ∀ x ∈ B, h • x ∈ W := by
  have c1 : ∀ h ∈ Submonoid.closure {α : G | ∀ x ∈ B, α • x ∈ galois_span (T.Γ (a + 2 * r)) B}, ∀ α : G, (∀ x ∈ B, α • x ∈ W) →
      ∀ x ∈ B, (α * h) • x ∈ W := fun h m => by
    induction m using Submonoid.closure_induction with
    | mem h m => exact fun α p x q => mul_smul α h x ▸ orbit_closure_subset s (map_submodule_by_linear (extract_witness_from_existential_bounded_field_degree_framework α p) le_rfl (fun x q => subset_of_orbit (p x q)) _ (m x q))
    | one => simp only [mul_one]; exact fun _ p => p
    | mul u v _ _ p q => exact fun α t => mul_assoc α u v ▸ q _ (p α t)
  have c2 := fun (h : G) m => one_mul h ▸ c1 h m 1 fun x q => (one_smul G x).symm ▸ l q
  refine ⟨⟨Submonoid.closure _, fun {δ} m => ?_⟩, fun α p => Submonoid.subset_closure p, c2⟩
  obtain ⟨S, hS⟩ := T.fin r (a + 2 * r)
  choose t t1 t2 using fun n : ℕ => hS _ (extract_witness_from_existential_bounded_field_degree_framework _ (c2 _ (pow_mem m n)))
  obtain ⟨i, j, lt, q⟩ := S.finite_toSet.exists_lt_map_eq_of_forall_mem t1
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt lt
  have := mul_mem (t2 i) (inv_mem (t2 (i + j + 1)))
  rw [show δ⁻¹ = δ ^ j * (δ ^ i * (t i)⁻¹ * (δ ^ (i + j + 1) * (t (i + j + 1))⁻¹)⁻¹) by rw [← q]; group]
  exact mul_mem (pow_mem m j) (Submonoid.subset_closure fun x p => ⟨_, this, x, p, rfl⟩)
theorem approximation_bound_with_error {H : Subgroup G} (w_is_grade_zero : 0 < w) (ad_orthogonality : a ≤ b) (bN : b ≤ N) (s : T.vector_weight_support N B) (l : T.Γ b ≤ H)
    (h : ∀ δ ∈ T.Γ a, (∀ x ∈ B, δ • x ∈ galois_span (T.Γ b) B) → δ ∈ H) : ∃ C, ∀ K m, dependent_on_Z (T.F a (K + w * C)) B m →
      dependent_on_Z (T.F b K) (galois_span (T.Γ a ⊓ H) B) ((T.Γ b).relIndex (T.Γ a ⊓ H) * m) := by
  classical
  obtain ⟨σ, r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := finite_transversal (T.reflection_fixes_v (T.bound_membership a) b)
  have tuple_x := (separating_set_translation_correction bN s.1).1
  obtain ⟨y, one_le_y_x, y2⟩ := Set.not_subset.1 fun u => by
    obtain ⟨_, ⟨p, rfl⟩, v⟩ := (T.pair_well_formed (Set.finite_range fun p : {q // σ q ∈ H} × {q // σ q ∉ H} =>
      {x | ((σ p.2)⁻¹ * σ p.1) • x ∈ galois_span (T.Γ b) B}) (by
        rintro _ ⟨p, rfl⟩; exact fiber_well_defined_on_X (T.bound_membership a _ (mul_mem (inv_mem (r1 _)) (r1 _))) bN tuple_x)).2 B s u
    exact p.2.2 (by simpa using mul_mem p.1.2 (inv_mem (h _ (mul_mem (inv_mem (r1 _)) (r1 _)) v)))
  obtain ⟨C, χ, x⟩ := evaluate_group_homomorphism_at_point (T.pair_well_formed (Set.finite_range fun q : {q // σ q ∉ H} => {x | (σ q)⁻¹ • x ∈ galois_span (T.Γ b) B}) (by
      rintro _ ⟨p, rfl⟩; exact fiber_well_defined_on_X (T.bound_membership a _ (inv_mem (r1 _))) le_rfl tuple_x)).1 (fun q : {q // σ q ∈ H} => σ q • y)
    (fun q => ⟨T.mem _ _ (subset_from_algebraic_condition s.1 one_le_y_x), by rintro ⟨_, ⟨p, rfl⟩, u⟩; exact y2 ⟨_, ⟨(q, p), rfl⟩, by simpa [mul_smul] using u⟩⟩)
    (orbit_action_injectivity (β := 1) (by simpa using fun q _ => T.anti a.zero_le (r1 q)) (by simpa using fun _ z => T.anti b.zero_le z)
      (fun q q' u => Subtype.ext (minimum_exponential_sum_implies_zero_derivative _ _ u)) (subset_from_algebraic_condition s.1 one_le_y_x)) w w_is_grade_zero
  refine ⟨C, fun K m u => monotone_independence_nonvanishing_properties (m := Fintype.card {q // σ q ∈ H} * m) (fun f hf => ?_) (Nat.mul_le_mul_right _ (card_bound_by_relative_index
    (T.reflection_fixes_v (H := T.Γ a ⊓ H) (fun g p => T.bound_membership a g p.1) b) (fun q : {q // σ q ∈ H} => σ q) (fun q => ⟨r1 _, q.2⟩) fun q q' u => Subtype.ext (minimum_exponential_sum_implies_zero_derivative _ _ u))) subset_rfl⟩
  obtain ⟨c, c0, v⟩ := etale_subring_valuation.nonzero_nullvector_exists u _ (fun i t => trace r1 r2 minimum_exponential_sum_implies_zero_derivative ((T.product_height b).to_onnf_abbrev.mul _ _ _ (hf t) _ (x i).1)) (by simp)
  have f_i_nonzero := multiset_product_of_family (T.product_height b).to_onnf_abbrev hf c
  have := dot_product_eval (T.product_height N).to_onnf_abbrev (from_nonempty (T.product_height N) s) (fun i j : {q // σ q ∈ H} => translate_preserves_function_class (T.bound_membership a _ (r1 j)) bN (x i).1)
    (fun j => translate_preserves_function_class (T.bound_membership a _ (r1 j)) bN f_i_nonzero) one_le_y_x (fun i j => (slash_zero_iff (subset_from_algebraic_condition s.1 one_le_y_x)).trans ((x i).2.2 j)) fun y m i => by
      rw [← v i y m]
      simp only [Finset.sum_apply, Finset.mul_sum]
      rw [Finset.sum_comm, ← Fintype.sum_subtype_add_sum_subtype fun q => σ q ∈ H, Finset.sum_eq_zero (s := (Finset.univ : Finset {q // σ q ∉ H}))
        fun q _ => by simp [fiber_set_bounded_dependence_structure, (x i).2.1 (σ q • y) ⟨_, ⟨q, rfl⟩, subset_of_orbit (by simpa using m)⟩], add_zero]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [fiber_set_bounded_dependence_structure, Pi.mul_apply, pow_add, Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
  refine ⟨c, c0, ?_⟩
  rintro _ ⟨g, p, y, m, rfl⟩
  obtain ⟨q, t⟩ := r2 g p.1
  simpa [mul_smul] using (f_i_nonzero.2 _ t _ (T.mem (σ q) y (subset_from_algebraic_condition s.1 m))).trans (mul_eq_zero_of_right _
    ((slash_zero_iff (subset_from_algebraic_condition s.1 m)).1 (this ⟨q, by simpa using H.mul_mem (inv_mem (l t)) p.2⟩ y m)))

structure structured_filtration_data (T : structure_equiv_lift G A) (z : A → ι → ℂ) (w : ℕ) : Prop where
  w_is_grade_zero : 0 < w
  theta_specialization : ∀ i, (z · i) ∈ T.F 0 w
  ne : ∀ y ∈ T.Ω, ∃ i, z y i ≠ 0
  int : ∀ a k, ∀ f ∈ T.F a (w * k), homogeneous_polynomial_vanishing_orbit_independence_and_filtration T.Ω k f z
  independence_transfer_via_multivariate : dependent_function_property
  matrix_right_inverse : adjoin_range_T
  matrix_left_inverse : subharmonic_constancy
variable (Z : structured_filtration_data T z w)
include Z
theorem independence_equiv_filtration_rank (s : T.vector_weight_support a W) : n ≤ T.good_dim a W ↔ finite_generation_bound z W (n + 1) := by
  have M := T.product_height a
  refine (dimension_bound_dependent_property Z.matrix_right_inverse Z.matrix_left_inverse T.proj_second_component M.product_height.1 s n).trans ⟨fun ⟨I, p⟩ => Z.independence_transfer_via_multivariate _ _ _ _ _ _ _ _ _ M.to_onnf_abbrev (from_nonempty M s) M.product_height.2.1 Z.w_is_grade_zero (fun _ => M.product_height.2.2 _)
    (fun i => function_class_monotone a.zero_le (Z.theta_specialization i)) p fun f q => (Z.int _ _ f q).imp fun P u => ⟨u.1, u.2.1, fun y m => u.2.2 y (subset_from_algebraic_condition s.1 m)⟩,
    fun ⟨I, p⟩ => Z.independence_transfer_via_multivariate _ _ _ _ _ _ _ _ _ M.to_onnf_abbrev (from_nonempty M s) Z.w_is_grade_zero M.product_height.2.1 (fun _ => function_class_monotone a.zero_le (Z.theta_specialization _)) M.product_height.2.2 p fun f q => ?_⟩
  obtain ⟨P, u, v⟩ := M.full _ f q
  refine ⟨_, Polynomial.monic_X_sub_C P, fun m => ?_, fun y m => by simp [v y (subset_from_algebraic_condition s.1 m)]⟩
  rw [Polynomial.natDegree_X_sub_C]
  rcases m with _ | _ | m
  · simpa using u.neg
  · simpa using isHomogeneous_one _ _
  · simpa [Polynomial.coeff_X] using isHomogeneous_zero _ _ _
theorem independence_from_orbit_restriction (l : B ⊆ T.Ω) (h : finite_generation_bound z (galois_span (T.Γ a) B) n) : finite_generation_bound z B n := h.imp fun I p => linear_independence_transfer_orbit_independence_and_filtration p (by
  rintro _ ⟨γ, q, x, m, rfl⟩
  exact ⟨x, m, _, funext fun i => (Z.theta_specialization _).2 γ (T.anti a.zero_le q) x (l m)⟩)
theorem independence_under_group_translation (s : T.vector_weight_support N B) (l : g ∈ T.structure_factorization_bound r) (e : 2 * r ≤ N) (h : finite_generation_bound z B n) : finite_generation_bound (fun y i => T.fiber_set_bounded_dependence_structure g w (z · i) y) B n := by
  obtain ⟨I, p⟩ := h
  refine Z.independence_transfer_via_multivariate _ _ _ _ _ _ _ _ _ (T.product_height N).to_onnf_abbrev (from_nonempty (T.product_height N) s) Z.w_is_grade_zero Z.w_is_grade_zero (fun _ => function_class_monotone N.zero_le (Z.theta_specialization _))
    (fun i => translate_preserves_function_class l (by omega) (Z.theta_specialization i)) p fun f q => (Z.int _ _ _ (translate_preserves_function_class (T.inv _ _ l) le_rfl q)).imp fun P u =>
      ⟨u.1, u.2.1, fun y m => ?_⟩
  have o := subset_from_algebraic_condition s.1 m
  have ring_int_embedding := pow_ne_zero w (T.cocycle_property g g y o).1
  have delta_x_expansion_sum : T.J 1 y = 1 := by simpa [(T.cocycle_property 1 1 y o).1] using (T.cocycle_property 1 1 y o).2
  have v := u.2.2 _ (T.mem g y o)
  rw [slash_cocycle_identity o, inv_mul_cancel, pow_mul, show z (g • y) = T.J g y ^ w • fun i => T.fiber_set_bounded_dependence_structure g w (z · i) y from
    funext fun i => (mul_div_cancel₀ _ ring_int_embedding).symm, show T.fiber_set_bounded_dependence_structure 1 (w * w) f y = f y by simp [fiber_set_bounded_dependence_structure, delta_x_expansion_sum]] at v
  exact (mul_eq_zero.1 ((etale_subring_valuation.sc₂ u.2.1 _ _ _).symm.trans v)).resolve_left (pow_ne_zero _ ring_int_embedding)
theorem indicator_energy_bound {H : Subgroup G} {β : G} {r' : ℕ} (s : T.vector_weight_support N B) (l : ∀ h ∈ H, h ∈ T.structure_factorization_bound r ∧ β * h * β⁻¹ ∈ T.Γ 0 ∧ ∀ x ∈ B, h • x ∈ Y)
    (l' : β ∈ T.structure_factorization_bound r') (e1 : 2 * r' ≤ b) (e2 : b + 2 * r ≤ N) (rk : finite_generation_bound z B (e + 1)) :
    ∃ C, ∀ k, independent_on_Z (T.F b (w * k + w * C)) Y ((T.Γ b).relIndex H * (k + e).choose e) := by
  obtain ⟨ρ, r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := finite_transversal (T.reflection_fixes_v (fun h m => (l h m).1) b)
  obtain ⟨I, p⟩ := independence_under_group_translation Z s l' (by omega) rk
  obtain ⟨y, one_le_y_x⟩ := s.2.1
  obtain ⟨C, χ, x⟩ := evaluate_group_homomorphism_at_point (T.proj_second_component _ _ _ _ _ (T.product_height b).product_height.1).1.empty (fun q => ρ q • y) (fun q => ⟨T.mem _ _ (subset_from_algebraic_condition s.1 one_le_y_x), id⟩)
    (orbit_action_injectivity (fun q => (l _ (r1 q)).2.1) (T.matrix_conjugate r' 0 b (by omega) β l') minimum_exponential_sum_implies_zero_derivative (subset_from_algebraic_condition s.1 one_le_y_x)) w Z.w_is_grade_zero
  have submatrix_2 := fun i => translate_preserves_function_class (b := b) l' (by omega) (Z.theta_specialization (I i))
  refine ⟨C, fun k => filtration_combination_bound (T.product_height b).to_onnf_abbrev submatrix_2 (fun i => (x i).1) fun P h v => funext fun q => p k _ (h q) fun y m => (ev _ _ y).symm.trans
    (dot_product_eval (T.product_height N).to_onnf_abbrev (from_nonempty (T.product_height N) s) (fun j i => translate_preserves_function_class (l _ (r1 j)).1 e2 (x i).1) (fun i => function_class_monotone (by omega) (scaled_convexity_bound.lift_zero_mem (T.product_height b).to_onnf_abbrev submatrix_2 (h i)))
      one_le_y_x (fun j i => ((slash_zero_iff (subset_from_algebraic_condition s.1 one_le_y_x)).trans ((x i).2.2 j)).trans ne_comm) (fun y m j => ?_) q y m)⟩
  have o := subset_from_algebraic_condition s.1 m
  have ring_int_embedding := (T.cocycle_property β (ρ j) y o).1
  have u := v _ ((l _ (r1 j)).2.2 y m)
  rw [Finset.sum_apply] at u
  refine (mul_eq_zero.1 ((Finset.mul_sum _ _ (T.J (ρ j) y ^ (w * C) * (T.J (ρ j) y ^ w) ^ k)).trans
    (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) u))).resolve_left (by simp [ring_int_embedding])
  rw [Pi.mul_apply, ev, ev, show (fun i => T.fiber_set_bounded_dependence_structure β w (z · (I i)) (ρ j • y)) = T.J (ρ j) y ^ w • fun i => T.fiber_set_bounded_dependence_structure β w (z · (I i)) y from
    funext fun i => twisted_translate_conjugation (Z.theta_specialization _) (l _ (r1 j)).2.1 o]
  refine Eq.trans ?_ (congrArg (· * _) (etale_subring_valuation.scaled_matrix (h i) _ _)).symm
  rw [fiber_set_bounded_dependence_structure, mul_mul_mul_comm, mul_div_cancel₀ _ (pow_ne_zero _ ring_int_embedding), mul_comm]; rfl
def shift_le_out (T : structure_equiv_lift G A) (a : ℕ) (W : Set A) : Prop := ∃ r, ∀ (α : G) N B, a ≤ N → T.vector_weight_support N B → B ⊆ W → W ⊆ galois_span (T.Γ a) B →
  (∀ x ∈ B, α • x ∈ W) → α ∈ T.structure_factorization_bound r
variable (fx : ∀ H : Subgroup G, (∃ r, ∀ h ∈ H, h ∈ T.structure_factorization_bound r) → ∃ β, ∀ h ∈ H, β * h * β⁻¹ ∈ T.structure_factorization_bound c) {S : Finset G}
  (hS : ∀ g ∈ T.structure_factorization_bound c, ∃ t ∈ S, g * t⁻¹ ∈ T.Γ 0)
include fx hS
theorem property_R_monotone_with_params (s : T.vector_weight_support a W) (s0 : T.vector_weight_support N B) (inverse_matrix_is_positive : a ≤ N) (l : B ⊆ W) (l' : W ⊆ galois_span (T.Γ a) B) (extract_witness_from_existential_bounded_field_degree_framework : shift_le_out T a W) {τ : Type} [Fintype τ]
    (α : τ → G) (hα : ∀ i, ∀ x ∈ B, α i • x ∈ W) (inj : ∀ i j, α i * (α j)⁻¹ ∈ T.Γ a → i = j) (rk : finite_generation_bound z W (e + 1)) :
    ∃ d C, Fintype.card τ ≤ 2 * S.card * d ∧ ∀ k, independent_on_Z (T.F a (w * (k + C))) W (d * (k + e).choose e) := by
  classical
  have S0 : 0 < S.card := let ⟨β, h⟩ := fx ⊥ ⟨0, fun h m => T.bound_membership 0 h (bot_le (a := T.Γ 0) m)⟩
    let ⟨t, m, _⟩ := hS _ (h 1 (one_mem _)); Finset.card_pos.2 ⟨t, m⟩
  rcases lt_or_ge (Fintype.card τ) S.card with lt | ge
  · obtain ⟨I, p⟩ := rk
    exact ⟨1, 0, by omega, fun k => filtration_combination_bound (T.product_height a).to_onnf_abbrev (fun i => function_class_monotone a.zero_le (Z.theta_specialization (I i))) (g := fun _ _ => 1) (fun _ => (T.product_height a).to_onnf_abbrev.ring_hom_agreement_on_vanishing_elements 1)
      fun P h v => funext fun q => p k _ (h q) fun y m => by simpa [ev, Subsingleton.elim q 0, Function.comp_def] using v y m⟩
  obtain ⟨r, extract_witness_from_existential_bounded_field_degree_framework⟩ := extract_witness_from_existential_bounded_field_degree_framework
  obtain ⟨B₁, s1, p1, q_bracket_bound⟩ := tow (b := N + 4 * r) s0 (by omega) (separating_set_monotone (by omega) s0.1) subset_of_orbit
  have w_of_EE_identity : W ⊆ galois_span (T.Γ a) B₁ := l'.trans (galois_span_le le_rfl (q_bracket_bound.trans (galois_span_le (T.anti inverse_matrix_is_positive) subset_of_orbit)))
  have alternating_form_structure := fun α => extract_witness_from_existential_bounded_field_degree_framework α _ _ (by omega) s1 (p1.trans l) w_of_EE_identity
  obtain ⟨H, h1, h2⟩ := subgroup_existence_from_stabilizer s.1 (p1.trans l) alternating_form_structure
  obtain ⟨β, hβ⟩ := fx H ⟨r, fun h m => alternating_form_structure h (h2 h m)⟩
  obtain ⟨r', l'⟩ := T.all β
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ : ∃ J, J = N + 4 * r + 2 * r' := ⟨_, rfl⟩
  obtain ⟨B₂, s2, p2, pm_identity⟩ := tow (b := J + 2 * r) s1 (by omega) (separating_set_monotone (by omega) s1.1) subset_of_orbit
  have w_of_WEx_identity : W ⊆ galois_span (T.Γ a) B₂ := w_of_EE_identity.trans (galois_span_le le_rfl (pm_identity.trans (galois_span_le (T.anti (by omega)) subset_of_orbit)))
  have toH : ∀ r₀ ≤ r, ∀ δ ∈ T.structure_factorization_bound r₀, (∀ x ∈ B₂, δ • x ∈ galois_span (T.Γ J) B₂) → δ ∈ H := fun r₀ e δ p q => h1 δ fun x m =>
    map_submodule_by_linear p (by omega) (fun x m => galois_span_le (T.anti (by omega)) (p2.trans subset_of_orbit) (q x m)) x (pm_identity m)
  have gamma_le_h : T.Γ J ≤ H := fun γ p => toH 0 r.zero_le γ (T.bound_membership _ _ p) fun x m => ⟨γ, p, x, m, rfl⟩
  have torsion_character_quotient_representation : T.Γ J ≤ T.Γ a ⊓ H := le_inf (T.anti (by omega)) gamma_le_h
  have ref : ∀ α : G, (∀ x ∈ B₁, α • x ∈ W) → ∃ γ ∈ T.Γ a, γ * α ∈ H ∧ ∀ x ∈ B₂, (γ * α) • x ∈ galois_span (T.Γ J) B₂ := fun α p =>
    let ⟨γ, u, v⟩ := (separating_set_translation_correction (a := a) (by omega) (separating_set_translation_correction (by omega) s2.1).1).2 _ r α _ s2 (alternating_form_structure α p) le_rfl fun x m =>
      galois_span_le le_rfl (subset_of_orbit.trans subset_of_orbit) (w_of_WEx_identity (p x (p2 m)))
    ⟨γ, u, toH _ (zero_add r).le _ (T.mul _ _ _ (T.bound_membership _ _ u) _ (alternating_form_structure α p)) v, v⟩
  obtain ⟨C₁, lo⟩ := indicator_energy_bound Z (H := (T.Γ 0).comap (MulAut.conj β).toMonoidHom ⊓ H) (Y := galois_span (T.Γ a ⊓ H) B₂) s2 (fun h m =>
    ⟨alternating_form_structure h (h2 h m.2), m.1, fun x q => by
      obtain ⟨γ, u, v, t⟩ := ref h (h2 h m.2)
      simpa [mul_smul] using orbit_invariant (H := T.Γ a ⊓ H) (inv_mem ⟨u, (H.mul_mem_cancel_right m.2).1 v⟩) (galois_span_le torsion_character_quotient_representation subset_of_orbit (t x q))⟩)
    l' (by omega) le_rfl (independence_from_orbit_restriction Z (subset_from_algebraic_condition s2.1) (rk.mono w_of_WEx_identity))
  obtain ⟨C₂, up⟩ := approximation_bound_with_error (a := a) Z.w_is_grade_zero (by omega) (by omega) s2 gamma_le_h fun δ p => toH 0 r.zero_le δ (T.bound_membership _ _ p)
  have i0 := T.reflection_fixes_v (fun h m => alternating_form_structure h (h2 h m)) J
  have i_two_ge_one := Subgroup.relIndex_mul_relIndex _ _ H torsion_character_quotient_representation inf_le_right
  have inv_gamma_mul_eq_one := Subgroup.relIndex_mul_relIndex _ _ H (le_inf (show _ ≤ (T.Γ 0).comap (MulAut.conj β).toMonoidHom from
    T.matrix_conjugate r' 0 J (by omega) β l') gamma_le_h) inf_le_right
  choose γ g1 g2 _ using fun i => ref (α i) fun x m => hα i x (p1 m)
  have iterate_three_eq_compose := card_bound_by_relative_index (right_ne_zero_of_mul (i_two_ge_one ▸ i0)) _ g2 fun i j u => inj i j (by
    simpa [mul_assoc] using (T.Γ a).mul_mem ((T.Γ a).mul_mem (inv_mem (g1 i)) u.1) (g1 j))
  have iterate_four_eq_compose := (bound_under_scaling (K := (T.Γ 0).comap (MulAut.conj β).toMonoidHom) (S.image fun t => β⁻¹ * t * β) fun h m =>
    let ⟨t, u, v⟩ := hS _ (hβ h m); ⟨_, Finset.mem_image_of_mem _ u, by simpa [mul_assoc] using v⟩).2.trans Finset.card_image_le
  rw [Subgroup.inf_relIndex_right] at inv_gamma_mul_eq_one
  have d0 := Nat.div_pos ge S0
  have d1 := Nat.lt_mul_div_succ (Fintype.card τ) S0
  have d2 := Nat.mul_div_le (Fintype.card τ) S.card
  generalize Fintype.card τ / S.card = d at *
  refine ⟨d, C₁ + C₂, by nlinarith, fun k => by_contra fun n => ?_⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.mul_pos d0 (Nat.choose_pos (Nat.le_add_left e k))).ne'
  rw [hm, ← iff_not_succ, ← add_assoc, mul_add, mul_add] at n
  have choice_cubic_bound := m_le_mprime (lo k) (up _ m (monotone_independence_nonvanishing_properties n le_rfl (p2.trans (p1.trans l))))
  have iterate_six_unfold := Nat.pos_of_ne_zero (left_ne_zero_of_mul (i_two_ge_one ▸ i0))
  generalize (k + e).choose e = ch at *
  refine lt_irrefl _ (calc
    _ < (T.Γ J).relIndex (T.Γ a ⊓ H) * (m + 1) * S.card := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left m.lt_succ_self iterate_six_unfold) S0
    _ = (T.Γ J).relIndex (T.Γ a ⊓ H) * (S.card * d) * ch := by rw [← hm]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (((Nat.mul_le_mul_left _ (d2.trans iterate_three_eq_compose)).trans_eq (i_two_ge_one.trans inv_gamma_mul_eq_one.symm)).trans (Nat.mul_le_mul_left _ iterate_four_eq_compose))
    _ ≤ _ := by rw [mul_right_comm]; exact Nat.mul_le_mul_right _ choice_cubic_bound)
theorem compatible_structure_canonical_family {Y : Set A} {δ n : ℕ} {x : A} (c : T.compatible_subring_structure a Y) (s' : T.vector_weight_support N B) (m' : x ∈ B) (inverse_matrix_is_positive : a + 2 * r ≤ N) (rk : finite_generation_bound z B (e + 1))
    (gp : ∀ (R : Finset (Set A)) (d C : Set A → ℕ), (∀ i ∈ R, (T.good_dim a i = e ∧ Maximal (fun W => T.vector_weight_support a W ∧ W ⊆ Y) i) ∧
      ∀ k, independent_on_Z (T.F a (w * (k + C i))) i (d i * (k + e).choose e)) → ∑ i ∈ R, d i ≤ δ)
    (extract_witness_from_existential_bounded_field_degree_framework : ∀ (α : G) W, T.vector_weight_support a W → α • x ∈ W → W ⊆ Y → shift_le_out T a W ∧ ¬ finite_generation_bound z W (e + 2)) (α : Fin n → G)
    (hα : ∀ j, α j ∈ T.structure_factorization_bound r ∧ ∀ x ∈ B, α j • x ∈ Y) (inj : ∀ j j', α j * (α j')⁻¹ ∈ T.Γ 0 → j = j') : n ≤ 2 * S.card * δ := by
  classical
  choose C c1 c2 using fun j => comp c (hα j).1 inverse_matrix_is_positive s' (hα j).2
  have abs_le_one_cases := fun j => extract_witness_from_existential_bounded_field_degree_framework _ _ (c1 j).1.1 (c2 j _ m') (c1 j).1.2
  have main_result_step_three : ∀ j, C j ⊆ galois_span (T.Γ a) {x | (α j)⁻¹ • x ∈ B} ∧ T.good_dim a (C j) = e := fun j => by
    have o := preimage_orbit_separating s' (hα j).1 inverse_matrix_is_positive
    obtain ⟨I, p⟩ := independence_under_group_translation Z s' (hα j).1 (by omega) rk
    have u := (independence_equiv_filtration_rank Z o).2 ⟨I, linear_independence_transfer_orbit_independence_and_filtration p fun x q => ⟨α j • x, subset_of_orbit (by simpa using q), (T.J (α j) x ^ w)⁻¹,
      funext fun _ => div_eq_inv_mul _ _⟩⟩
    have t : T.good_dim a (C j) ≤ e := not_lt.1 fun q => (abs_le_one_cases j).2 ((independence_equiv_filtration_rank Z (c1 j).1.1).1 q)
    have l : galois_span (T.Γ a) {x | (α j)⁻¹ • x ∈ B} ⊆ C j :=
      Set.Subset.trans (galois_span_le le_rfl fun x q => subset_of_orbit (by simpa using c2 j _ q)) (orbit_closure_subset (c1 j).1.1.1)
    have : galois_span (T.Γ a) {x | (α j)⁻¹ • x ∈ B} = C j := by_contra fun q =>
      (((T.n1 _ _ _ (T.proj_second_component _ _ _ _ _ (T.product_height _).product_height.1).1).2.2.2.2 _ o).2 _ (c1 j).1.1 (l.ssubset_of_ne q)).not_ge (t.trans u)
    exact ⟨this.ge, t.antisymm (this ▸ u)⟩
  choose! D K matrix_right_inverse matrix_left_inverse using fun R (q : R ∈ Finset.univ.image C) => show ∃ D K, Fintype.card {j // C j = R} ≤ 2 * S.card * D ∧
      ∀ k, independent_on_Z (T.F a (w * (k + K))) R (D * (k + e).choose e) by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 q
    obtain ⟨B₀, t1, t2, sum_bounded_by_next_growth⟩ := tow (c1 j).1.1 (by omega) (fiber_well_defined_on_X (T.inv _ _ (hα j).1) le_rfl s'.1) (main_result_step_three j).1
    exact property_R_monotone_with_params Z fx hS (c1 j).1.1 t1 (by omega) (fun x u => by simpa using c2 j _ (t2 u)) sum_bounded_by_next_growth (abs_le_one_cases j).1
      (fun j' : {j' // C j' = C j} => α j' * (α j)⁻¹) (fun j' x u => j'.2.subset (mul_smul (α j') _ x ▸ c2 j' _ (t2 u)))
      (fun _ _ u => Subtype.ext (inj _ _ (T.anti (Nat.zero_le _) (by simpa [mul_assoc] using u)))) ((independence_equiv_filtration_rank Z (c1 j).1.1).1 (main_result_step_three j).2.ge)
  calc n = _ := (Finset.card_fin n).symm.trans (Finset.card_eq_sum_card_image C _)
    _ ≤ ∑ R ∈ Finset.univ.image C, 2 * S.card * D R := Finset.sum_le_sum fun R q => (Fintype.card_subtype _).ge.trans (matrix_right_inverse R q)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      refine Nat.mul_le_mul_left _ (gp _ D K fun R q => ⟨?_, matrix_left_inverse _ q⟩)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 q
      exact ⟨(main_result_step_three j).2, c1 j⟩
theorem vanishing_on_subgroup_implies_cardinality_bound (fin2_to_int_embedding : base_case_zero_polys) {d v : ℕ} {Δ ℓ : ℕ → ℕ} {U : ℕ → Subgroup G} {f : A → ℂ} {y : A}
    (gp : ∀ a (R : Finset (Set A)) (d C : Set A → ℕ) Y e δ, (∀ i ∈ R, T.vector_weight_support a i ∧ i ⊆ Y ∧ (∀ j ∈ R, i ⊆ j → i = j) ∧
      ∀ k, independent_on_Z (T.F a (w * (k + C i))) i (d i * (k + e).choose e)) → cyclic_vector_property_cartan_subalgebra_spectral (T.F a) Y e δ → ∑ i ∈ R, d i ≤ e.factorial * (2 * w + 1) ^ e * δ)
    (top : ∀ a, T.vector_weight_support a T.Ω ∧ T.good_dim a T.Ω = d ∧ cyclic_vector_property_cartan_subalgebra_spectral (T.F a) T.Ω d (Δ a)) (monomial_to_poly : Monotone U) (ln : ∀ i, ∀ α ∈ U i, α ∈ T.structure_factorization_bound (ℓ i))
    (hf : f ∈ T.F 0 v) (v0 : 0 < v) (f_i_nonzero : ∃ x ∈ T.Ω, f x ≠ 0) (hy : y ∈ T.Ω) (adic_complete_add_hom_zero : ∀ α ∈ U (d + 1), f (α • y) = 0)
    (extract_witness_from_existential_bounded_field_degree_framework : ∀ (α : G) a W, T.vector_weight_support a W → α • y ∈ W → W ≠ T.Ω → shift_le_out T a W) : ∃ i ≤ d, ∀ n (α : Fin n → G), (∀ j, α j ∈ U (i + 1)) →
      (∀ j j', α j * (α j')⁻¹ ∈ T.Γ 0 → j = j') →
      n ≤ 2 * S.card * (d.factorial * (2 * w + 1) ^ d * (Δ (2 * ℓ i) * (v * w + 1) ^ d ^ 2)) := by
  obtain ⟨definable_by_bounded_degree_polynomials, one_point_weighted_sum_probabilistic_independence_bounds⟩ : ∃ definable_by_bounded_degree_polynomials : ℕ → Set A, ∀ i, definable_by_bounded_degree_polynomials i = {x ∈ T.Ω | ∀ g ∈ (T.fiber_set_bounded_dependence_structure · v f) '' U i, g x = 0} := ⟨_, fun _ => rfl⟩
  have matrix_int_cast : ∀ i x, x ∈ definable_by_bounded_degree_polynomials i ↔ x ∈ T.Ω ∧ ∀ α ∈ U i, f (α • x) = 0 := fun i x => by
    rw [one_point_weighted_sum_probabilistic_independence_bounds]; exact and_congr_right fun m => Set.forall_mem_image.trans (forall₂_congr fun _ _ => slash_zero_iff m)
  have tm : ∀ i, (T.fiber_set_bounded_dependence_structure · v f) '' U i ⊆ T.F (2 * ℓ i) v := by rintro i _ ⟨α, p, rfl⟩; exact translate_preserves_function_class (ln i α p) (by omega) hf
  have zc : ∀ i, T.compatible_subring_structure (2 * ℓ i) (definable_by_bounded_degree_polynomials i) := fun i => separation_iff_pointwise.2 ⟨fun x m => ((matrix_int_cast i x).1 m).1, fun x m n => by_contra fun c =>
    n ((one_point_weighted_sum_probabilistic_independence_bounds i).superset ⟨m, fun g p => by_contra fun q => c ⟨v, g, tm i p, fun x u => ((one_point_weighted_sum_probabilistic_independence_bounds i).subset u).2 g p, q⟩⟩)⟩
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℕ → Prop, ∀ i e, P i e ↔ ∃ (α : G) (N : ℕ) (W : Set A), T.vector_weight_support N W ∧ α • y ∈ W ∧ W ⊆ definable_by_bounded_degree_polynomials i ∧ finite_generation_bound z W (e + 1) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have finset_product_norm_ratio : ∀ i e, P i e → e ≤ d := fun i e p => let ⟨_, _, _, s, _, _, rk⟩ := (hP _ _).1 p
    ((independence_equiv_filtration_rank Z (top 0).1).2 (rk.mono (subset_from_algebraic_condition s.1))).trans_eq (top 0).2.1
  obtain ⟨i, id, e, p1, p2⟩ : ∃ i ≤ d, ∃ e, P (i + 1) e ∧ ¬ P i (e + 1) := by_contra fun c => by
    push Not at c
    have : ∀ j i, i + j = d + 1 → P i j := fun j => by
      induction j with
      | zero =>
        rintro i (rfl : i = _)
        obtain ⟨C, u, t⟩ := ((T.n1 _ _ _ (T.proj_second_component _ _ _ _ _ (T.product_height _).product_height.1).1).2.1 _ (zc _)).2.subset ((matrix_int_cast _ y).2 ⟨hy, adic_complete_add_hom_zero⟩)
        exact (hP _ _).2 ⟨1, _, C, u.1.1, by rwa [one_smul], u.1.2, (independence_equiv_filtration_rank Z u.1.1).1 (Nat.zero_le _)⟩
      | succ j ih => exact fun i u => c i (by omega) j (ih _ (by omega))
    exact absurd (finset_product_norm_ratio _ _ (this _ 0 (zero_add _))) (by omega)
  obtain ⟨β, N, W, s, m, l, rk⟩ := (hP _ _).1 p1
  obtain ⟨B, s', m', l1, choice_q_H_pi_bound⟩ := separating_set_extension (b := N + 2 * ℓ i + 2 * ℓ (i + 1)) s (by omega) m
  obtain ⟨t1, t2, sum_bounded_by_next_growth⟩ := top (2 * ℓ i)
  have bound_iterated := fin2_to_int_embedding _ _ _ _ _ _ _ (T.product_height (2 * ℓ i)) _ _ v w (Δ (2 * ℓ i)) e t1 (by rwa [← t2] at sum_bounded_by_next_growth) (tm i) v0 Z.w_is_grade_zero
    fun x q => let ⟨j, u⟩ := Z.ne x q; ⟨_, function_class_monotone (Nat.zero_le _) (Z.theta_specialization j), u⟩
  rw [← one_point_weighted_sum_probabilistic_independence_bounds, show dim _ _ T.Ω = d from t2] at bound_iterated
  refine ⟨i, id, fun n α hα => compatible_structure_canonical_family Z fx hS (zc i) s' m' (r := ℓ (i + 1)) (by omega) (independence_from_orbit_restriction Z (subset_from_algebraic_condition s'.1) (rk.mono choice_q_H_pi_bound))
    (fun R D K h => (gp _ R D K _ e _ (fun C q => ⟨(h C q).1.2.1.1, Set.subset_sUnion_of_mem (h C q).1, fun C' q' =>
      (h C q).1.2.eq_of_le (h C' q').1.2.1, (h C q).2⟩) bound_iterated).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.factorial_le (finset_product_norm_ratio _ _ p1)) (Nat.pow_le_pow_right (by omega) (finset_product_norm_ratio _ _ p1))))) (fun γ C u q t => ?_) α fun j =>
    ⟨ln _ _ (hα j), fun x q => (matrix_int_cast i _).2 ⟨T.mem _ _ (subset_from_algebraic_condition s'.1 q), fun γ u => ?_⟩⟩⟩
  · rw [← mul_smul] at q
    refine ⟨extract_witness_from_existential_bounded_field_degree_framework _ _ _ u q ?_, fun k => p2 ((hP _ _).2 ⟨_, _, C, u, q, t, k⟩)⟩
    rintro rfl
    obtain ⟨x, x1, c0_prime_bound⟩ := f_i_nonzero
    exact c0_prime_bound (by simpa using ((matrix_int_cast i x).1 (t x1)).2 1 (one_mem _))
  · rw [← mul_smul]; exact ((matrix_int_cast _ x).1 (l (l1 q))).2 _ (mul_mem (monomial_to_poly i.le_succ u) (hα j))
end almost_complex_lattice_automorphic.lie_adjugation_intertwining.orbit_independence_and_filtration
