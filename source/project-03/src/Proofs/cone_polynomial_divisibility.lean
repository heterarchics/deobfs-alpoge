module
public import Proofs.effective_solution_property
public import Proofs.valuation_derivative_bounds
public import Proofs.char_bound_avoidance

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

universe u

variable {Ω : Type u} {B : Type} [CommRing B] {k K : Ω → Type} [∀ o, Field (k o)] [∀ o, IsAlgClosed (k o)]
  [∀ o, Field (K o)] [∀ o, Algebra (k o) (K o)] [∀ o, transcendental_extension_class_valuation_derivation_degree (k o) (K o)] {σ : hyperbolic_graph_data}

namespace hyperbolic_graph_data

section Defs

variable (σ) (ev : ∀ o, B →+* k o) (ξ υ : ∀ o, K o) (G : σ.Γ → B[X][Y])

def cone_specialization_condition (N : σ.poly_degree_bound_structure → B[X][Y]) : Prop :=
  ∀ o, σ.extended_polynomial_valuation_conditions (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o))) fun s => (N s).map (mapRingHom (ev o))

abbrev cone_evaluation_at_point (o : Ω) (w : ℕ) (u : B[X][Y]) : K o :=
  σ.specialized_aeval_ratio (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o))) w (u.map (mapRingHom (ev o)))

def cone_weight_membership (w : ℕ) (u : B[X][Y]) : Prop :=
  poly_degree_le (w * σ.degree_param_map_ring_hom_group ^ 2) u ∧ ∀ o, σ.cone_evaluation_at_point ev ξ υ G o w u ∈ def_zsmul_submodule (k o) (ξ o) w

end Defs

variable [∀ o, CharZero (k o)] {ev : ∀ o, B →+* k o} {ξ υ : ∀ o, K o} {G : σ.Γ → B[X][Y]} {N : σ.poly_degree_bound_structure → B[X][Y]}

private def cone_numerator_polynomial {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.poly_degree_bound_structure → R[X][Y]) (c : σ.Γ) (w : ℕ) :
    R[X][Y] :=
  (N (σ.s c 0) ^ (σ.degree_param_map_ring_hom_group + 2) * σ.aux_poly G N c ^ σ.degree_param_map_ring_hom_group) ^ w

private def cone_denominator_polynomial {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.poly_degree_bound_structure → R[X][Y]) (c : σ.Γ) (w : ℕ) :
    R[X][Y] :=
  (σ.cover_poly G N c * derivative (G σ.base_point_of_sigma) ^ (σ.degree_param_map_ring_hom_group - 1)) ^ w

private theorem cone_numerator_map_compat {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : σ.Γ → R[X][Y])
    (N : σ.poly_degree_bound_structure → R[X][Y]) (c : σ.Γ) (w : ℕ) :
    (cone_numerator_polynomial G N c w).map (mapRingHom f) =
      cone_numerator_polynomial (fun c => (G c).map (mapRingHom f)) (fun s => (N s).map (mapRingHom f)) c w := by
  simp only [cone_numerator_polynomial, Polynomial.map_pow, Polynomial.map_mul, map_ring_hom_map_ring_hom_group_3]

private theorem map_commutes_map_ring_hom_group {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : σ.Γ → R[X][Y])
    (N : σ.poly_degree_bound_structure → R[X][Y]) (c : σ.Γ) (w : ℕ) :
    (cone_denominator_polynomial G N c w).map (mapRingHom f) =
      cone_denominator_polynomial (fun c => (G c).map (mapRingHom f)) (fun s => (N s).map (mapRingHom f)) c w := by
  simp only [cone_denominator_polynomial, Polynomial.map_pow, Polynomial.map_mul, map_ring_hom_map_ring_hom_group_4, Polynomial.derivative_map]

private theorem iff_divisibility {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.poly_degree_bound_structure → R[X][Y])
    (c : σ.Γ) (w : ℕ) (u u' : R[X][Y]) : σ.transition_divisibility G N c w u u' ↔
      G σ.base_point_of_sigma ∣ u * cone_numerator_polynomial G N c w - σ.transition_poly N c (w * σ.degree_param_map_ring_hom_group ^ 2) u' * cone_denominator_polynomial G N c w :=
  Iff.rfl

private def linear_mul_by {R : Type} [CommRing R] (N : σ.poly_degree_bound_structure → R[X][Y]) (c : σ.Γ) (d : ℕ) (r : R[X][Y]) :
    R[X][Y] →ₗ[R] R[X][Y] where
  toFun q := σ.transition_poly N c d q * r
  map_add' q q' := by
    have := aeval_triple_linear (S := R[X][Y]) Finset.univ d (fun _ : Fin 2 => (1 : R)) ![q, q']
      (N (σ.s c 0)) (N (σ.s c 1)) (N (σ.s c 2))
    simp only [Fin.sum_univ_two, one_smul, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    simp only [transition_poly, this, add_mul]
  map_smul' b q := by
    have := aeval_triple_linear (S := R[X][Y]) {()} d (fun _ => b) (fun _ => q)
      (N (σ.s c 0)) (N (σ.s c 1)) (N (σ.s c 2))
    simp only [Finset.sum_singleton] at this
    simp only [transition_poly, this, RingHom.id_apply, smul_mul_assoc]

private theorem linear_mul_by_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (N : σ.poly_degree_bound_structure → R[X][Y])
    (c : σ.Γ) (d : ℕ) (r q : R[X][Y]) :
    (linear_mul_by N c d r q).map (mapRingHom f) =
      linear_mul_by (fun s => (N s).map (mapRingHom f)) c d (r.map (mapRingHom f)) (q.map (mapRingHom f)) := by
  change (σ.transition_poly N c d q * r).map (mapRingHom f) =
    σ.transition_poly (fun s => (N s).map (mapRingHom f)) c d (q.map (mapRingHom f)) * r.map (mapRingHom f)
  rw [Polynomial.map_mul, map_ring_hom_map_ring_hom_group_2]

private theorem linear_mul_by_apply {R : Type} [CommRing R] (N : σ.poly_degree_bound_structure → R[X][Y]) (c : σ.Γ) (d : ℕ)
    (r q : R[X][Y]) : linear_mul_by N c d r q = σ.transition_poly N c d q * r :=
  rfl

private theorem ring_hom_map_preserves_relation {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {G : σ.Γ → R[X][Y]}
    {N : σ.poly_degree_bound_structure → R[X][Y]} {c : σ.Γ} {w : ℕ} {u u' : R[X][Y]} (hT : σ.transition_divisibility G N c w u u') :
    σ.transition_divisibility (fun c => (G c).map (mapRingHom f)) (fun s => (N s).map (mapRingHom f)) c w
      (u.map (mapRingHom f)) (u'.map (mapRingHom f)) := by
  rw [iff_divisibility] at hT ⊢
  have := Polynomial.map_dvd (mapRingHom f) hT
  rwa [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, cone_numerator_map_compat, map_commutes_map_ring_hom_group, ← map_ring_hom_map_ring_hom_group_2] at this

private abbrev index_type_sigma_bool {J : Type} (w : J → ℕ) (n : ℕ) : Type := Σ j, Bool × bounded_degree_index (w j * n ^ 2)

private def define_linear_polynomial {R : Type} [CommRing R] {J : Type} {w : J → ℕ} {n : ℕ} (t : index_type_sigma_bool w n → R) (j : J)
    (b : Bool) : R[X][Y] :=
  sum_monomial_from_coefficients fun q => t ⟨j, b, q⟩

private def case_split_polynomial_map_ring_hom_group {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.poly_degree_bound_structure → R[X][Y]) {J : Type} [DecidableEq J]
    (w : J → ℕ) (m : J → R[X][Y]) : Option J → index_type_sigma_bool w σ.degree_param_map_ring_hom_group → R[X][Y]
  | none, ⟨j, false, q⟩ => m j * monomial q.1.2.val (monomial q.1.1.val 1)
  | none, ⟨_, true, _⟩ => 0
  | some j, ⟨j', false, q⟩ =>
    if j' = j then monomial q.1.2.val (monomial q.1.1.val 1) * cone_numerator_polynomial G N (σ.base 1) (w j') else 0
  | some j, ⟨j', true, q⟩ => if j' = j then
      -linear_mul_by N (σ.base 1) (w j' * σ.degree_param_map_ring_hom_group ^ 2) (cone_denominator_polynomial G N (σ.base 1) (w j'))
        (monomial q.1.2.val (monomial q.1.1.val 1)) else 0

private theorem case_split_polynomial_map_map_ring_hom_group {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : σ.Γ → R[X][Y])
    (N : σ.poly_degree_bound_structure → R[X][Y]) {J : Type} [DecidableEq J] (w : J → ℕ) (m : J → R[X][Y]) (e : Option J)
    (l : index_type_sigma_bool w σ.degree_param_map_ring_hom_group) :
    (case_split_polynomial_map_ring_hom_group G N w m e l).map (mapRingHom f) = case_split_polynomial_map_ring_hom_group (fun c => (G c).map (mapRingHom f))
      (fun s => (N s).map (mapRingHom f)) w (fun j => (m j).map (mapRingHom f)) e l := by
  obtain ⟨j', b, q⟩ := l
  cases e <;> cases b <;> simp only [case_split_polynomial_map_ring_hom_group] <;> (try split_ifs) <;>
    simp [cone_numerator_map_compat, map_commutes_map_ring_hom_group, linear_mul_by_map, Polynomial.map_mul, Polynomial.map_neg]

private theorem sum_none_case_decomposition {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.poly_degree_bound_structure → R[X][Y]) {J : Type}
    [Fintype J] [DecidableEq J] (w : J → ℕ) (m : J → R[X][Y]) (t : index_type_sigma_bool w σ.degree_param_map_ring_hom_group → R) :
    ∑ l, t l • case_split_polynomial_map_ring_hom_group G N w m none l = ∑ j, m j * define_linear_polynomial t j false := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool, define_linear_polynomial, polynomial_as_linear_combination, Finset.mul_sum]
  simp [case_split_polynomial_map_ring_hom_group]

private theorem sum_some_case_decomposition {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.poly_degree_bound_structure → R[X][Y]) {J : Type}
    [Fintype J] [DecidableEq J] (w : J → ℕ) (m : J → R[X][Y]) (t : index_type_sigma_bool w σ.degree_param_map_ring_hom_group → R) (j : J) :
    ∑ l, t l • case_split_polynomial_map_ring_hom_group G N w m (some j) l = define_linear_polynomial t j false * cone_numerator_polynomial G N (σ.base 1) (w j) -
      linear_mul_by N (σ.base 1) (w j * σ.degree_param_map_ring_hom_group ^ 2) (cone_denominator_polynomial G N (σ.base 1) (w j)) (define_linear_polynomial t j true) := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single j]
  · rw [Fintype.sum_prod_type, Fintype.sum_bool, define_linear_polynomial, define_linear_polynomial, polynomial_as_linear_combination, polynomial_as_linear_combination,
      map_sum, Finset.sum_mul]
    simp [case_split_polynomial_map_ring_hom_group, Finset.sum_neg_distrib]
    abel
  · intro j' _ hj
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp [case_split_polynomial_map_ring_hom_group, hj]
  · simp

private theorem iff_sum_divisibility {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.poly_degree_bound_structure → R[X][Y])
    {J : Type} [Fintype J] [DecidableEq J] (w : J → ℕ) (m : J → R[X][Y]) (t : index_type_sigma_bool w σ.degree_param_map_ring_hom_group → R)
    (j : J) :
    σ.transition_divisibility G N (σ.base 1) (w j) (define_linear_polynomial t j false) (define_linear_polynomial t j true) ↔
      G σ.base_point_of_sigma ∣ ∑ l, t l • case_split_polynomial_map_ring_hom_group G N w m (some j) l := by
  rw [sum_some_case_decomposition, iff_divisibility, linear_mul_by_apply]

section Field

variable {k₀ K₀ : Type} [Field k₀] [Field K₀] [Algebra k₀ K₀] {x y : K₀} {G₀ : σ.Γ → k₀[X][Y]}
  {N₀ : σ.poly_degree_bound_structure → k₀[X][Y]}

private def valuation_submodule_map_ring_hom_group (Q : place_type_measure_minkowski_constructions k₀ K₀) (a : ℤ) : Submodule k₀ K₀ where
  carrier := {f | Q.1 f ≤ WithZero.exp a}
  add_mem' {f g} ha hb := show Q.1 (f + g) ≤ WithZero.exp a from Q.1.map_add_le ha hb
  zero_mem' := by simp
  smul_mem' c f hf := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · simpa [Algebra.smul_def, Q.2.2 c hc] using hf

private theorem valuation_submodule_mem_iff_map_ring_hom_group {Q : place_type_measure_minkowski_constructions k₀ K₀} {a : ℤ} {f : K₀} : f ∈ valuation_submodule_map_ring_hom_group Q a ↔ Q.1 f ≤ WithZero.exp a :=
  Iff.rfl

private def linear_map_from_coefficients_map_ring_hom_group {J : Type} {w : J → ℕ} {n : ℕ} (e : ∀ j, bounded_degree_index (w j * n ^ 2) → K₀) (j₀ : J) :
    (index_type_sigma_bool w n → k₀) →ₗ[k₀] K₀ :=
  ∑ q, (LinearMap.proj (R := k₀) (φ := fun _ : index_type_sigma_bool w n => k₀) ⟨j₀, false, q⟩).smulRight (e j₀ q)

private theorem eval_monomial_composition_eq {J : Type} {w : J → ℕ} (j₀ : J) (t : index_type_sigma_bool w σ.degree_param_map_ring_hom_group → k₀) :
    linear_map_from_coefficients_map_ring_hom_group (fun j q => σ.specialized_aeval_ratio x y G₀ (w j) (monomial q.1.2.val (monomial q.1.1.val 1))) j₀ t =
      σ.specialized_aeval_ratio x y G₀ (w j₀) (define_linear_polynomial t j₀ false) := by
  rw [define_linear_polynomial, polynomial_as_linear_combination, specialized_aeval_ratio, eval_linear_combination_linear_recurrence_and_polynomial_bounds]
  simp [linear_map_from_coefficients_map_ring_hom_group]

private theorem valuation_exp_characterization {v : ℤᵐ⁰} {a : ℤ} (h1 : v ≤ WithZero.exp a) (h2 : ¬v ≤ WithZero.exp (a - 1)) :
    v = WithZero.exp a := by
  have boolean_component_weight : v ≠ 0 := by
    rintro rfl
    exact h2 zero_le
  rw [← WithZero.exp_log boolean_component_weight] at h1 h2 ⊢
  rw [WithZero.exp_le_exp] at h1 h2
  congr 1
  omega

variable [IsAlgClosed k₀] [CharZero k₀] [transcendental_extension_class_valuation_derivation_degree k₀ K₀]

private theorem extended_polynomial_valuation_conditions.existence_of_coefficient_decomposition_map_ring_hom_group (h : σ.extended_polynomial_valuation_conditions x y G₀ N₀) {J : Type} [Fintype J] [DecidableEq J] {w : J → ℕ}
    (hw : ∀ j, 0 < w j) (m : J → k₀[X][Y]) {s : J → K₀} (hs : ∀ j, s j ∈ def_zsmul_submodule k₀ x (w j)) :
    ∃ t : index_type_sigma_bool w σ.degree_param_map_ring_hom_group → k₀, (∀ j, σ.specialized_aeval_ratio x y G₀ (w j) (define_linear_polynomial t j false) = s j) ∧
      ∀ j, G₀ σ.base_point_of_sigma ∣ ∑ l, t l • case_split_polynomial_map_ring_hom_group G₀ N₀ w m (some j) l := by
  have hp := h.core_evaluation_step
  have hk := char_zero_implies_all_bounds k₀ σ.degree_param_map_ring_hom_group
  choose q₀ hq₀ e₀ using fun j => hp.exists_poly_decomposition_sigma hk σ.base_point_of_sigma (hw j) (hs j)
  choose q₁ hq₁ e₁ using fun j => hp.exists_poly_decomposition_sigma hk (σ.base 1) (hw j) (hs j)
  let t : index_type_sigma_bool w σ.degree_param_map_ring_hom_group → k₀ := fun l =>
    coefficient_extraction_linear_recurrence_and_polynomial_bounds (w l.1 * σ.degree_param_map_ring_hom_group ^ 2) (cond l.2.1 (q₁ l.1) (q₀ l.1)) l.2.2
  have t₀ : ∀ j, define_linear_polynomial t j false = q₀ j := fun j => by
    change sum_monomial_from_coefficients (coefficient_extraction_linear_recurrence_and_polynomial_bounds (w j * σ.degree_param_map_ring_hom_group ^ 2) (q₀ j)) = q₀ j
    exact polynomial_of_coeff_roundtrip (hq₀ j)
  have t₁ : ∀ j, define_linear_polynomial t j true = q₁ j := fun j => by
    change sum_monomial_from_coefficients (coefficient_extraction_linear_recurrence_and_polynomial_bounds (w j * σ.degree_param_map_ring_hom_group ^ 2) (q₁ j)) = q₁ j
    exact polynomial_of_coeff_roundtrip (hq₁ j)
  refine ⟨t, fun j => ?_, fun j => ?_⟩
  · rw [t₀, e₀ j, hp.base_evaluation_equality]
  · rw [← iff_sum_divisibility, t₀, t₁, hp.evaluation_equivalence (σ.base 1) _ (hq₁ j), ← hp.base_evaluation_equality, ← e₀ j,
      e₁ j]

omit [IsAlgClosed k₀] [transcendental_extension_class_valuation_derivation_degree k₀ K₀] [CharZero k₀] in
private theorem extended_polynomial_valuation_conditions.divisibility_from_coefficient_match (h : σ.extended_polynomial_valuation_conditions x y G₀ N₀) {J : Type} [Fintype J] [DecidableEq J] {w : J → ℕ}
    (m : J → k₀[X][Y]) {s : J → K₀} (t : index_type_sigma_bool w σ.degree_param_map_ring_hom_group → k₀)
    (height_one_spectrum_of_maximal : ∀ j, σ.specialized_aeval_ratio x y G₀ (w j) (define_linear_polynomial t j false) = s j) (c : k₀[X][Y])
    (hc : aevalAeval x y c = ∑ j, aevalAeval x y (m j) *
      (s j * aevalAeval x y (derivative (G₀ σ.base_point_of_sigma)) ^ (w j * σ.degree_param_map_ring_hom_group))) :
    G₀ σ.base_point_of_sigma ∣ c - ∑ l, t l • case_split_polynomial_map_ring_hom_group G₀ N₀ w m none l := by
  obtain ⟨hp, -, hy⟩ := h.core_evaluation_step.consequences_map_ring_hom_group
  rw [← hp.dual_vanishing_equivalence, sum_none_case_decomposition, map_sub, hc, map_sum, sub_eq_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← height_one_spectrum_of_maximal j, specialized_aeval_ratio, aeval_ratio_derivative_power, div_mul_cancel₀ _ (pow_ne_zero _ hy), map_mul]

end Field

omit [∀ o, CharZero (k o)] in
private theorem cone_specialization_condition.base_condition_from_t (h : σ.cone_specialization_condition ev ξ υ G N) {J : Type} {w : J → ℕ}
    (t : index_type_sigma_bool w σ.degree_param_map_ring_hom_group → B) (j : J)
    (hT : σ.transition_divisibility G N (σ.base 1) (w j) (define_linear_polynomial t j false) (define_linear_polynomial t j true)) :
    σ.cone_weight_membership ev ξ υ G (w j) (define_linear_polynomial t j false) := by
  refine ⟨has_property_linear_recurrence_and_polynomial_bounds_2 _, fun o => ?_⟩
  have hp := (h o).core_evaluation_step
  have hT' := ring_hom_map_preserves_relation (ev o) hT
  simp only [define_linear_polynomial, ← coeff_map_ring_hom_linear_recurrence_and_polynomial_bounds] at hT'
  have := hp.eval_membership_under_cover (h o).cover ((hp.evaluation_equivalence (σ.base 1) _ (has_property_linear_recurrence_and_polynomial_bounds_2 _)).1 hT')
  rwa [coeff_map_ring_hom_linear_recurrence_and_polynomial_bounds] at this

omit [∀ o, IsAlgClosed (k o)] [∀ o, transcendental_extension_class_valuation_derivation_degree (k o) (K o)] [∀ o, CharZero (k o)] in
theorem cone_specialization_condition.G_c_monic_and_degree_properties (h : σ.cone_specialization_condition ev ξ υ G N) (hB : has_effective_solution_property ev) (c : σ.Γ) :
    (G c).Monic ∧ (G c).coeff σ.degree_param_map_ring_hom_group = 1 ∧ poly_degree_le σ.degree_param_map_ring_hom_group (G c) ∧ poly_degree_le (G c).natDegree (G c) := by
  obtain ⟨hm, hc, hn⟩ := hB.G_c_monic_and_degree_properties (fun o => (h o).core_evaluation_step.monic c) fun o => (h o).natDegree_eq c
  refine ⟨hm, hc, hB.good_polynomial_divisibility fun o => (h o).core_evaluation_step.poly_degree_le_2 c, ?_⟩
  rcases subsingleton_or_nontrivial B with hs | hs
  · intro i j hij
    exact absurd (Subsingleton.elim _ _) hij
  · have : σ.degree_param_map_ring_hom_group ≤ (G c).natDegree := le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero)
    have e := le_antisymm hn this
    rw [e]
    exact hB.good_polynomial_divisibility fun o => (h o).core_evaluation_step.poly_degree_le_2 c

theorem cone_specialization_condition.existence_of_lift_under_base_condition (h : σ.cone_specialization_condition ev ξ υ G N) (hB : has_effective_solution_property ev) (c : σ.Γ) {w : ℕ}
    (hw : 0 < w) {u : B[X][Y]} (hu : σ.cone_weight_membership ev ξ υ G w u) :
    ∃ A : bounded_degree_index (w * σ.degree_param_map_ring_hom_group ^ 2) → B, σ.transition_divisibility G N c w u (sum_monomial_from_coefficients A) := by
  let T' o := linear_mul_by (fun s => (N s).map (mapRingHom (ev o))) c (w * σ.degree_param_map_ring_hom_group ^ 2)
    (cone_denominator_polynomial (fun c => (G c).map (mapRingHom (ev o))) (fun s => (N s).map (mapRingHom (ev o))) c w)
  have key : ∀ o, ∃ q : (k o)[X][Y], poly_degree_le (w * σ.degree_param_map_ring_hom_group ^ 2) q ∧
      (G σ.base_point_of_sigma).map (mapRingHom (ev o)) ∣ (u * cone_numerator_polynomial G N c w).map (mapRingHom (ev o)) - T' o q := by
    intro o
    have hp := (h o).core_evaluation_step
    obtain ⟨q, hq, e⟩ := hp.exists_poly_decomposition_sigma (char_zero_implies_all_bounds _ _) c hw (hu.2 o)
    refine ⟨q, hq, ?_⟩
    have := (iff_divisibility _ _ c w _ q).1 ((hp.evaluation_equivalence c _ hq).2 e)
    rwa [Polynomial.map_mul, cone_numerator_map_compat]
  exact hB.linear_map_divisibility_lift (h.G_c_monic_and_degree_properties hB σ.base_point_of_sigma).1 (linear_mul_by N c (w * σ.degree_param_map_ring_hom_group ^ 2) (cone_denominator_polynomial G N c w))
    T' (fun o q => by rw [linear_mul_by_map, map_commutes_map_ring_hom_group]) key

theorem cone_specialization_condition.divided_power_module_end_realization (h : σ.cone_specialization_condition ev ξ υ G N) (hB : has_effective_solution_property ev) {J : Type} [Fintype J]
    {w : J → ℕ} (hw : ∀ j, 0 < w j) (c : B[X][Y]) (m : J → B[X][Y])
    (h_solution_exists : ∀ o, ∃ s : J → K o, (∀ j, s j ∈ def_zsmul_submodule (k o) (ξ o) (w j)) ∧
      aevalAeval (ξ o) (υ o) (c.map (mapRingHom (ev o))) =
        ∑ j, aevalAeval (ξ o) (υ o) ((m j).map (mapRingHom (ev o))) * (s j *
          aevalAeval (ξ o) (υ o) (derivative ((G σ.base_point_of_sigma).map (mapRingHom (ev o)))) ^ (w j * σ.degree_param_map_ring_hom_group))) :
    ∃ u : J → B[X][Y], (∀ j, σ.cone_weight_membership ev ξ υ G (w j) (u j)) ∧ G σ.base_point_of_sigma ∣ c - ∑ j, m j * u j := by
  classical
  have key : ∀ o, ∃ t : index_type_sigma_bool w σ.degree_param_map_ring_hom_group → k o, ∀ e : Option J,
      (G σ.base_point_of_sigma).map (mapRingHom (ev o)) ∣ (e.elim c fun _ => 0).map (mapRingHom (ev o)) -
        ∑ l, t l • (case_split_polynomial_map_ring_hom_group G N w m e l).map (mapRingHom (ev o)) := by
    intro o
    obtain ⟨s, hs, hc⟩ := h_solution_exists o
    obtain ⟨t, height_one_spectrum_of_maximal, pred_trace⟩ := (h o).existence_of_coefficient_decomposition_map_ring_hom_group hw (fun j => (m j).map (mapRingHom (ev o))) hs
    refine ⟨t, fun e => ?_⟩
    simp only [case_split_polynomial_map_map_ring_hom_group]
    cases e with
    | none => exact (h o).divisibility_from_coefficient_match _ t height_one_spectrum_of_maximal _ hc
    | some j => simpa only [Option.elim, Polynomial.map_zero, zero_sub, dvd_neg] using pred_trace j
  obtain ⟨t, ht⟩ := hB.pointwise_divisibility_lift (fun _ => (h.G_c_monic_and_degree_properties hB σ.base_point_of_sigma).1) (case_split_polynomial_map_ring_hom_group G N w m) key
  have hT : ∀ j, σ.transition_divisibility G N (σ.base 1) (w j) (define_linear_polynomial t j false) (define_linear_polynomial t j true) := fun j =>
    (iff_sum_divisibility G N w m t j).2 (by simpa only [Option.elim, zero_sub, dvd_neg] using ht (some j))
  refine ⟨fun j => define_linear_polynomial t j false, fun j => h.base_condition_from_t t j (hT j), ?_⟩
  simpa only [Option.elim, sum_none_case_decomposition] using ht none

theorem cone_specialization_condition.approximation_with_vanishing_conditions (h : σ.cone_specialization_condition ev ξ υ G N) (hB : has_effective_solution_property ev) {J : Type} [Fintype J]
    {w : J → ℕ} (hw : ∀ j, 0 < w j) (m : J → B[X][Y]) (j₀ : J) (c : ℕ) (Z : ∀ o, Set (place_type_measure_minkowski_constructions (k o) (K o)))
    (morphism_evaluation_at_points : ∀ o, Finite (Z o) ∧ Nat.card (Z o) ≤ c)
    (h_solution_exists : ∀ o, ∀ Q ∈ Z o, ∃ s : J → K o, (∀ j, s j ∈ def_zsmul_submodule (k o) (ξ o) (w j)) ∧
      ∑ j, aevalAeval (ξ o) (υ o) ((m j).map (mapRingHom (ev o))) * (s j *
          aevalAeval (ξ o) (υ o) (derivative ((G σ.base_point_of_sigma).map (mapRingHom (ev o)))) ^ (w j * σ.degree_param_map_ring_hom_group)) = 0 ∧
      valuation_exponential_condition ((w j₀ : ℤ) • finsupp_valuation (k o) (ξ o)) (s j₀) Q) :
    ∃ u : J → B[X][Y], (∀ j, σ.cone_weight_membership ev ξ υ G (w j) (u j)) ∧ G σ.base_point_of_sigma ∣ ∑ j, m j * u j ∧
      ∀ o, ∀ Q ∈ Z o, valuation_exponential_condition ((w j₀ : ℤ) • finsupp_valuation (k o) (ξ o)) (σ.cone_evaluation_at_point ev ξ υ G o (w j₀) (u j₀)) Q := by
  classical
  have : ∀ o, Finite (Z o) := fun o => (morphism_evaluation_at_points o).1
  let e o : ∀ j, bounded_degree_index (w j * σ.degree_param_map_ring_hom_group ^ 2) → K o := fun j q =>
    σ.specialized_aeval_ratio (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o))) (w j)
      (monomial q.1.2.val (monomial q.1.1.val 1))
  let U : ∀ o, Z o → Submodule (k o) (index_type_sigma_bool w σ.degree_param_map_ring_hom_group → k o) := fun o Q =>
    (valuation_submodule_map_ring_hom_group Q.1 (((w j₀ : ℤ) • finsupp_valuation (k o) (ξ o)) Q.1 - 1)).comap (linear_map_from_coefficients_map_ring_hom_group (e o) j₀)
  have key : ∀ o (Q : Z o), ∃ t : index_type_sigma_bool w σ.degree_param_map_ring_hom_group → k o, t ∉ U o Q ∧ ∀ e : Option J,
      (G σ.base_point_of_sigma).map (mapRingHom (ev o)) ∣ ∑ l, t l • (case_split_polynomial_map_ring_hom_group G N w m e l).map (mapRingHom (ev o)) := by
    intro o Q
    obtain ⟨s, hs, hc, hex⟩ := h_solution_exists o Q.1 Q.2
    obtain ⟨t, height_one_spectrum_of_maximal, pred_trace⟩ := (h o).existence_of_coefficient_decomposition_map_ring_hom_group hw (fun j => (m j).map (mapRingHom (ev o))) hs
    refine ⟨t, ?_, fun e => ?_⟩
    · rw [Submodule.mem_comap, valuation_submodule_mem_iff_map_ring_hom_group, eval_monomial_composition_eq, height_one_spectrum_of_maximal, hex, WithZero.exp_le_exp]
      omega
    · simp only [case_split_polynomial_map_map_ring_hom_group]
      cases e with
      | none =>
        have := (h o).divisibility_from_coefficient_match _ t height_one_spectrum_of_maximal 0 (by rw [map_zero, hc])
        simpa only [zero_sub, dvd_neg] using this
      | some j => exact pred_trace j
  obtain ⟨t, ht, hU⟩ := hB.avoidance_of_submodules_with_divisibility (fun _ => (h.G_c_monic_and_degree_properties hB σ.base_point_of_sigma).1) (case_split_polynomial_map_ring_hom_group G N w m) c
    (fun o => Z o) (fun o => (morphism_evaluation_at_points o).2) U key
  have hT : ∀ j, σ.transition_divisibility G N (σ.base 1) (w j) (define_linear_polynomial t j false) (define_linear_polynomial t j true) := fun j =>
    (iff_sum_divisibility G N w m t j).2 (ht (some j))
  have hreg : ∀ j, σ.cone_weight_membership ev ξ υ G (w j) (define_linear_polynomial t j false) := fun j =>
    h.base_condition_from_t t j (hT j)
  refine ⟨fun j => define_linear_polynomial t j false, hreg, by simpa only [sum_none_case_decomposition] using ht none, fun o Q hQ => ?_⟩
  have hn := hU o ⟨Q, hQ⟩
  rw [Submodule.mem_comap, valuation_submodule_mem_iff_map_ring_hom_group, eval_monomial_composition_eq] at hn
  simp only [define_linear_polynomial, coeff_map_ring_hom_linear_recurrence_and_polynomial_bounds] at hn
  exact valuation_exp_characterization ((mem_bounded_iff_valuation_bound.1 ((hreg j₀).2 o)) Q) hn

end hyperbolic_graph_data

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
