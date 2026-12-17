import Proofs.derivation_teichmuller
import Proofs.congruence_adic_completion
import Proofs.p_adic_relation_props

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.teichmuller_lifting_and_ramification.N
open Matrix almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.K almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.A almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.modulus_exponent_shifted
open matrix_degree_bounded (transcendental_witness refined_local_solution_data multiplier_structure transpose_2 le_pow_base_bound Over)

section
variable {p : ℕ} {R V : Type} [CommRing R] [CommRing V] {X : Set (R →+* V)} {f g : R}
variable (p X) in
def is_clearable_by_scaling : Prop := ∀ f, ¬ (p : R) ∣ f → ∃ x ∈ X, IsUnit (x f)
theorem is_clearable_by_scaling.unit_avoidance_subset (h : is_clearable_by_scaling p X) (q : Prime (p : R)) (n : ¬ (p : R) ∣ g) : is_clearable_by_scaling p {x ∈ X | IsUnit (x g)} := fun f c =>
  (h (f * g) fun d => (q.dvd_or_dvd d).elim c n).imp fun x u =>
    have := IsUnit.mul_iff.1 (map_mul x f g ▸ u.2); ⟨⟨u.1, this.2⟩, this.1⟩
variable (h : is_clearable_by_scaling p X) (r : IsRegular (p : V)) (n : ¬ IsUnit (p : V))
include h r n
theorem is_clearable_by_scaling.divisibility_lift_from_elements (k : ℕ) (e : ∀ x ∈ X, (p : V) ^ k ∣ x f) : (p : R) ^ k ∣ f := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    obtain ⟨g, rfl⟩ : (p : R) ∣ f := by_contra fun c => (h f c).elim fun x u =>
      n (isUnit_of_dvd_unit ((dvd_pow_self _ k.succ_ne_zero).trans (e x u.1)) u.2)
    rw [pow_succ']
    refine mul_dvd_mul_left _ (ih fun x u => ?_)
    obtain ⟨z, t⟩ := e x u
    rw [map_mul, map_natCast, pow_succ', mul_assoc] at t
    exact ⟨z, r.left t⟩
theorem is_clearable_by_scaling.eq (c : p_adic_complete_regular p R) (e : ∀ x ∈ X, x f = x g) : f = g := sub_eq_zero.1 (krull_intersection_zero c.2 fun k => by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact h.divisibility_lift_from_elements r n k fun x u => by rw [map_sub, e x u, sub_self]; exact dvd_zero _)
end

def extract_witness_from_existential_bounded_field_degree_framework {Q} (h : uniform_predicate_for_all_primes Q) (s : approx_condition_A) : ℕ := @Nat.find _ (Classical.decPred _) (h _ _ s.H s.hH.1)
theorem nat_find_le_bound {P : ℕ → Prop} {b : ℕ} (h : ∃ c, P c) (k : ∃ c ≤ b, P c) : @Nat.find _ (Classical.decPred _) h ≤ b :=
  let ⟨_, l, k⟩ := k; (@Nat.find_min' _ (Classical.decPred _) h _ k).trans l
theorem use {Q} (h : uniform_predicate_for_all_primes Q) {s : approx_condition_A} {p : ℕ} [Fact p.Prime] (l : extract_witness_from_existential_bounded_field_degree_framework h s < p) : Q p s.H s.μ ⊤ (extract_witness_from_existential_bounded_field_degree_framework h s) :=
  (@Nat.find_spec _ (Classical.decPred _) (h _ _ s.H s.hH.1)).2 ⊤ p _ Fact.out l (modulus_exponent_shifted.power_bounds s)

structure good_tuple_structure_polynomial_representation_and_determinant_solvers {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) (p : ℕ) [Fact p.Prime] extends approx_condition_A where
  v : transcendental_witness p
  c : vec_2 D.n ℝ
  𝔱 : nat_le_mul_class D.n
  δ : sq_matrix D.n ℚ
  (r m N : ℕ)
  K₁ : IntermediateField ℚ ℂ
  𝒢 : Set (matrix_degree_bounded.tale_data_structure C s K₁ N)
  𝒜 : ∀ M, Set (refined_local_solution_data v C s M)
  F : matrix_degree_bounded.good_family_conditions_adic_valuation_splitting v C s H 𝒜 𝒢 r m c 𝔱
  distance_bound_for_approximants_probabilistic_independence_bounds : r.Coprime p
  M_of : matrix_degree_bounded.matrix_split_data v C r m c 𝔱 δ
  pad : p_adic_complete_regular p v.V
  σ : ℂ ≃+* ℂ
  σ' : v.V →+* v.V
  sigma_is_unit : v.near_frobenius_condition σ ∧ ∀ x, (σ' x : ℂ) = σ x
  a₀ : refined_local_solution_data v C s 3
  x₀ : a₀.R →+* v.V
  E₀ : Matrix (Fin s.N) (Fin D.n) ℂ
  h_pull_family : a₀ ∈ 𝒜 3 ∧ a₀.is_pull_family x₀ c E₀
  G₀ : sq_matrix s.N v.V
  K : hensel_lift_structure p H μ ⊤
  p_adic_norm_formula : weight_decomposition_data.inductive_hypothesis_master_statement
  mor : weight_decomposition_data.uniqueness_part_inductive_claim
  can : weight_decomposition_data.valuation_agreement_on_range
  lt : extract_witness_from_existential_bounded_field_degree_framework weight_decomposition_data.special_theta_set toapprox_condition_A < p ∧ extract_witness_from_existential_bounded_field_degree_framework mor toapprox_condition_A < p ∧ extract_witness_from_existential_bounded_field_degree_framework can toapprox_condition_A < p
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : good_tuple_structure_polynomial_representation_and_determinant_solvers C p} {M M' d d' : ℕ} {a : refined_local_solution_data e.v C e.s M} {b : refined_local_solution_data e.v C e.s M'}
  {η : b.R →+* a.R} {g : GL (Fin e.s.N) a.R} {α β : sq_matrix D.n ℚ} {x : a.R →+* e.v.V} {k : sq_matrix e.s.N e.v.V} {y : vec_2 D.n ℝ}
  {E E' : Matrix (Fin e.s.N) (Fin D.n) ℂ} {φ : a.R →+* a.R} {G : sq_matrix e.s.N a.R}
variable (e) in
abbrev matrix_map_subtype : sq_matrix e.s.N e.v.V →+* sq_matrix e.s.N ℂ := e.v.V.subtype.mapMatrix
theorem matrix_map_subtype_injective : Function.Injective (matrix_map_subtype e) := Matrix.map_injective Subtype.val_injective
theorem nonunit_iff_valuation_lt_one {z : e.v.V} : ¬ IsUnit z ↔ e.v.V.valuation z < 1 := (e.v.V.valuation_lt_one_iff z)
theorem p_is_nonunit : ¬ IsUnit (p : e.v.V) := nonunit_iff_valuation_lt_one.2 e.v.lt
variable (a φ G) in
def prod_pow_units : matrix_inverse_data e.s.N e.s.m a.R := ⟨a.t, a.d, a.A, φ, G⟩
theorem t_is_divisible_by_p (m : a ∈ e.𝒜 M) : weight_decomposition_data.PerfectoidData p a.t := ⟨⟨a.list_to_fin_function, a.exists_compl_x⟩, (e.F.dom M a m).1, a.etale_and_subring⟩
theorem p_prime_in_ring (m : a ∈ e.𝒜 M) : Prime (p : a.R) := (e.p_adic_norm_formula p _ _ _ Fact.out (t_is_divisible_by_p m)).1
theorem lift_condition_for_members (m : a ∈ e.𝒜 M) : weight_decomposition_data.padic_data_structure p e.H ⊤ (prod_pow_units a φ G) :=
  ⟨⟨a.list_to_fin_function, a.exists_compl_x⟩, (e.p_adic_norm_formula p _ _ _ Fact.out (t_is_divisible_by_p m)).2.2.2.1, a.dt, fun _ _ _ => trivial, e.hH.2.1 ▸ a.valuation_implies⟩
theorem global_lift_condition : weight_decomposition_data.has_unit_determinant_submatrix e.H e.μ ⊤ (prod_pow_units a φ G) := ⟨e.s.low.trans (Equiv.subtypeEquivRight fun i => by
  have := e.hH.2.2 i
  rw [Fin.ext_iff, and_iff_left (AddSubgroup.mem_top _)]
  change _ = 0 ↔ _
  omega), a.global_lift_condition⟩
theorem lift_verification_with_data (m : a ∈ e.𝒜 M) (l : Lift p φ) (w : index_type_third_coproduct p e.H e.μ ⊤ G)
    (f : ∀ i, derivation_compatibility_condition_p_adic_valuation_galois_2 e.H (prod_pow_units a φ G) (prod_pow_units a φ G) (a.d i) (.id _) φ G) : (prod_pow_units a φ G).base_change_data p e.H e.μ ⊤ :=
  have o := lift_condition_for_members (φ := φ) (G := G) m
  ⟨⟨o.1, l⟩, o.2, o.3, o.4, o.5, global_lift_condition, fun i => by simpa [derivation_compatibility_condition_p_adic_valuation_galois_2, prod_pow_units, a.dt] using f i, w⟩
theorem galois_equiv_iff {R : Type} [CommRing R] {G : sq_matrix e.s.N R} : matrix_degree_bounded.strict_weight_vanishing G ↔ strict_weight_vanishing e.H e.μ G := forall₂_congr fun i j => by
  have := e.hH.2.2 i; have := e.hH.2.2 j
  exact imp_congr_left (by rw [Fin.lt_def]; omega)
theorem diagonal_matrix_identity (R : Type) [CommRing R] : diagonal (fun c => (p : R) ^ (2 - e.s.w c : ℕ)) = weight_condition_commute_frobenius p e.H e.μ R :=
  congrArg diagonal (funext fun i => congrArg _ (by have := e.hH.2.2 i; omega))
theorem m_divisible_by_three (m : a ∈ e.𝒜 M) : 3 ∣ M := let ⟨⟨k, h, _⟩, _⟩ := e.F.tag_of M a m; ⟨k, h⟩
theorem is_lift_unique (m : a ∈ e.𝒜 M) (h : a.is_pull_family x y E) (h' : a.is_pull_family x y E') : E = E' := by
  obtain ⟨γ, g, u, rfl⟩ := ((a.fr _ _ _ h).2.2 _ _).1 h'
  have : γ.1 = 1 := Matrix.ext fun i j => sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((mem_set_iff_norm_and_coprime.1
    (((e.M_of.sub_fin_succ (p * ((γ.1 - 1) i j).natAbs + 1) 0 (by simp)).1 y y (approximation_from_convergence (convergence_from h))).2 γ (set_antitone_in_M (m_divisible_by_three m) g)
      (u ▸ approximation_from_convergence (convergence_from h))).1).2 i j) (by
    have := Nat.le_mul_of_pos_left ((γ.1 - 1) i j).natAbs (Fact.out : p.Prime).pos
    rw [Int.natAbs_natCast, ← Matrix.sub_apply]; omega))
  rw [this, Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.mul_one]
theorem matrix_compatibility_under_map (m : a ∈ e.𝒜 M) (o : Over a b η g α) (h : a.is_pull_family x y E) :
    ∃ E', b.is_pull_family (x.comp η) (transpose_2 α y) E' ∧ E' * le_pow_base_bound α = matrix_map_subtype e (g.1.map x) * E := by
  obtain ⟨F₀, F', u, u', w⟩ := o.2.2.2 x y E h
  rw [is_lift_unique m u h, Nat.cast_one, one_smul] at w
  exact ⟨F', u', w⟩
theorem joint_condition_transfer (m : a ∈ e.𝒜 M) (o : Over a b η 1 1) (h : a.is_pull_family x y E) : b.is_pull_family (x.comp η) y E := by
  obtain ⟨F, u, w⟩ := matrix_compatibility_under_map m o h
  rw [one_integral_extension_automorphism, Matrix.mul_one, Units.val_one, Matrix.map_one _ (map_zero x) (map_one x), map_one, Matrix.one_mul] at w
  rwa [hom_identity_action, w] at u
theorem over_morphism_component_properties (o : Over a b η g α) : weight_condition_and_lattice_diff e.H ⊤ g.1 ∧ strict_weight_vanishing e.H e.μ g.1 ∧
    ∀ i, derivation_compatibility_condition_p_adic_valuation_galois_2 e.H (prod_pow_units a (.id _) 0) (prod_pow_units b (.id _) 0) (a.d i) (RingHom.id _) η g.1 :=
  ⟨⟨⟨g.isUnit, fun x => e.hH.2.1 ▸ (one_smul _ _).symm.trans (o.2.2.1 x)⟩, fun _ _ _ => trivial⟩, galois_equiv_iff.1 o.2.1, fun i => by
    have : (∑ j, a.d i (a.t j) • fun c => a.A j c) = a.A i := by simp [a.dt]
    have q := o.1 i
    rw [← this, ← e.hH.2.1] at q
    exact q⟩

variable (a x) in
def exists_relation_scaling (α : sq_matrix D.n ℚ) (k : sq_matrix e.s.N e.v.V) : Prop := ∃ E, a.is_pull_family x (transpose_2 α e.c) E ∧ E * le_pow_base_bound α = matrix_map_subtype e k * e.E₀
variable (a x k) in
def growth_bound_structure : Prop := ∃ d α, Nat.Coprime d p ∧ multiplier_structure D D d α ∧ exists_relation_scaling a x α k
theorem scaling_iff_under_over (m : a ∈ e.𝒜 M) (m' : b ∈ e.𝒜 M') (o : Over a b η g β) (h : a.is_pull_family x (transpose_2 α e.c) E) :
    exists_relation_scaling a x α k ↔ exists_relation_scaling b (x.comp η) (β * α) (g.1.map x * k) := by
  obtain ⟨F, u, w⟩ := matrix_compatibility_under_map m o h
  rw [← hom_composition_action] at u
  refine ⟨fun ⟨_, t, s⟩ => ⟨F, u, ?_⟩, fun ⟨_, t, s⟩ => ⟨E, h, ?_⟩⟩
  · rw [mul_integral_extension_automorphism_4, ← Matrix.mul_assoc, w, is_lift_unique m h t, Matrix.mul_assoc, s, map_mul, Matrix.mul_assoc]
  · rw [is_lift_unique m' t u, mul_integral_extension_automorphism_4, ← Matrix.mul_assoc, w, map_mul, Matrix.mul_assoc, Matrix.mul_assoc] at s
    obtain ⟨z, q⟩ := ((g.isUnit.map x.mapMatrix).map (matrix_map_subtype e)).exists_left_inv
    have q : z * matrix_map_subtype e (g.1.map x) = 1 := q
    rw [← Matrix.one_mul (E * _), ← q, Matrix.mul_assoc, s, ← Matrix.mul_assoc, q, Matrix.one_mul]
theorem growth_bound_structure.map (h : growth_bound_structure a x k) (m : a ∈ e.𝒜 M) (m' : b ∈ e.𝒜 M') (c : d.Coprime p) (u : multiplier_structure D D d β) (o : Over a b η g β) :
    growth_bound_structure b (x.comp η) (g.1.map x * k) :=
  let ⟨_, _, c', u', E, t⟩ := h; ⟨_, _, c.mul_left c', mul_integral_extension_automorphism_3 u u', (scaling_iff_under_over m m' o t.1).1 ⟨E, t⟩⟩
variable (e) in
def structure_involution_properties (P : ∀ {M} (a : refined_local_solution_data e.v C e.s M), (a.R →+* e.v.V) → sq_matrix e.s.N e.v.V → Prop) : Prop := ∀ M M', ∀ a ∈ e.𝒜 M, ∀ b ∈ e.𝒜 M',
  ∀ η g d α, Nat.Coprime d p → multiplier_structure D D d α → Over a b η g α → ∀ x k, growth_bound_structure a x k → (P a x k ↔ P b (x.comp η) (g.1.map x * k))
variable {P : ∀ {M} (a : refined_local_solution_data e.v C e.s M), (a.R →+* e.v.V) → sq_matrix e.s.N e.v.V → Prop}
theorem approximate_function (i : structure_involution_properties e P) {Q : Prop} (m : a ∈ e.𝒜 M) (m' : b ∈ e.𝒜 M') (c : d.Coprime p) (u : multiplier_structure D D d β) (o : Over a b η g β)
    (u' : multiplier_structure D D d α) (h : a.is_pull_family x (transpose_2 α e.c) E) :
    (∃ k, exists_relation_scaling a x α k ∧ (P a x k ↔ Q)) ↔ ∃ k, exists_relation_scaling b (x.comp η) (β * α) k ∧ (P b (x.comp η) k ↔ Q) := by
  have t := fun k s => i _ _ a m b m' η g d β c u o x k ⟨d, α, c, u', s⟩
  refine ⟨fun ⟨k, s, q⟩ => ⟨_, (scaling_iff_under_over m m' o h).1 s, (t k s).symm.trans q⟩, fun ⟨k, s, q⟩ => ?_⟩
  obtain ⟨z, w⟩ := (g.isUnit.map x.mapMatrix).exists_right_inv
  rw [← one_mul k, ← w, mul_assoc] at s q
  exact ⟨_, (scaling_iff_under_over m m' o h).2 s, (t _ ((scaling_iff_under_over m m' o h).2 s)).trans q⟩
theorem exists_k_equiv_base (i : structure_involution_properties e P) (m : a ∈ e.𝒜 M) (c : d.Coprime p) (u : multiplier_structure D D d α) (h : a.is_pull_family x (transpose_2 α e.c) E) :
    ∃ k, exists_relation_scaling a x α k ∧ (P a x k ↔ P e.a₀ e.x₀ 1) := by
  obtain ⟨-, b, graded_alg_hom_iterated, j, s⟩ := e.F.tag_of M a m
  have X := (convergence_from e.h_pull_family.2).choose_spec.1
  have u1 : multiplier_structure D D d 1 := norm_one_is_unit u.1
  have orthogonal_pair_l := (hom_identity_action e.c).symm ▸ e.h_pull_family.2
  obtain ⟨e₁, m₁, x₁, η₁, g₁, ⟨E₁, o₁⟩, q₁, v₁⟩ := e.F.image_set_under_morphism 1 d α e.c b graded_alg_hom_iterated _ _ (Nat.coprime_one_left p) c u X (joint_condition_transfer m s.2 h)
  obtain ⟨e₂, m₂, x₂, η₂, g₂, ⟨E₂, o₂⟩, q₂, v₂⟩ := e.F.image_set_under_morphism 1 d 1 e.c e.a₀ e.h_pull_family.1 _ _ (Nat.coprime_one_left p) c u1 X orthogonal_pair_l
  obtain ⟨e₃, m₃, ξ₁, ξ₂, f₁, f₂, x₃, w₁, w₂, rfl, rfl, E₃, tolerance_epsilon⟩ := e.F.meet _ e₁ m₁ e₂ m₂ _ _ _ _ _ o₁ o₂
  rw [← hom_identity_action e.c] at o₁ o₂ tolerance_epsilon
  rw [approximate_function i m graded_alg_hom_iterated c u1 s.2 u h, ← q₁, one_mul, ← mul_one α, ← approximate_function i m₁ graded_alg_hom_iterated c u v₁ u1 o₁, ← mul_one (1 : sq_matrix D.n ℚ),
    ← approximate_function i m₃ m₁ c u1 w₁ u1 tolerance_epsilon, approximate_function i m₃ m₂ c u1 w₂ u1 tolerance_epsilon, mul_one (1 : sq_matrix D.n ℚ), approximate_function i m₂ e.h_pull_family.1 c u1 v₂ u1 o₂, q₂, mul_one]
  exact ⟨1, ⟨_, orthogonal_pair_l, by rw [one_integral_extension_automorphism, map_one, Matrix.mul_one, Matrix.one_mul]⟩, Iff.rfl⟩
theorem predicate_equiv_base_point (i : structure_involution_properties e P) (m : a ∈ e.𝒜 M) (h : growth_bound_structure a x k) : P a x k ↔ P e.a₀ e.x₀ 1 := by
  obtain ⟨d, α, c, u, E, t, s⟩ := h
  obtain ⟨k', ⟨E', t', s'⟩, q⟩ := exists_k_equiv_base i m c u t
  rwa [matrix_map_subtype_injective (matrix_congruence_left_cancellation e.h_pull_family.2 (s.symm.trans (is_lift_unique m t t' ▸ s')))]
theorem exists_scaling_witness (m : a ∈ e.𝒜 M) (c : d.Coprime p) (u : multiplier_structure D D d α) (h : a.is_pull_family x (transpose_2 α e.c) E) : ∃ k, exists_relation_scaling a x α k :=
  (exists_k_equiv_base (P := fun _ _ _ => True) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl) m c u h).imp fun _ => And.left
theorem growth_bound_structure.gamma_in_level3_implies_L_property (h : growth_bound_structure a x k) (m : a ∈ e.𝒜 M) : weight_condition_and_lattice_diff e.H ⊤ k ∧ strict_weight_vanishing e.H e.μ k :=
  (predicate_equiv_base_point (P := fun _ _ k => weight_condition_and_lattice_diff e.H ⊤ k ∧ strict_weight_vanishing e.H e.μ k) (fun _ _ _ _ _ _ _ g _ _ _ _ o x k _ => by
    have u := map_weight_support_and_adic_conditions_3 (over_morphism_component_properties o).1 x
    have f := quotient_ker_map_first (over_morphism_component_properties o).2.1 x
    refine ⟨fun t => ⟨bounded_mul_F u t.1, relation_mul_limit_integral_valuation f t.2⟩, fun t => ?_⟩
    rw [← nonsing_inv_mul_cancel_left _ k (bounded_det_F u)]
    exact ⟨bounded_mul_F (action_inverse_id u) t.1, relation_mul_limit_integral_valuation (product_inverse_in_S f (bounded_det_F u)) t.2⟩) m h).2 ⟨one_weight_support_and_adic_conditions, one_satisfies_congruence⟩
theorem element_in_top_level (h : y ∈ D.X) (c) : y ∈ D.shifted_set ⊤ c := ⟨h, by
  rw [pi_eq_sum_univ' (y - c)]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single i 1, trivial, funext fun j => by
    simp [int_to_rat_coe, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)]⟩)⟩
theorem den (m : a ∈ e.𝒜 M) : is_clearable_by_scaling p {x | ∃ k, growth_bound_structure a x k} := fun f n => by
  obtain ⟨⟨M, rfl, c⟩, -⟩ := e.F.tag_of M a m
  obtain ⟨b, graded_alg_hom_iterated, η, l⟩ := e.F.loc _ a m f n
  obtain ⟨x, y, E, o⟩ := (e.F.dom _ b graded_alg_hom_iterated).2
  obtain ⟨α, x', E', ⟨⟨j, u⟩, -⟩, o', t⟩ := e.F.unit_sum M c a m ⊤ (.inl rfl) _ y (element_in_top_level (convergence_from o).choose_spec.1 _) E 1 1 (fun _ => f)
    (joint_condition_transfer graded_alg_hom_iterated l.1.2 o) (by simpa using l.2.1.map x)
  exact ⟨x', (exists_scaling_witness m (e.distance_bound_for_approximants_probabilistic_independence_bounds.pow_left j) u o').imp fun _ s => ⟨_, _, e.distance_bound_for_approximants_probabilistic_independence_bounds.pow_left j, u, s⟩, by simpa using t⟩

end almost_complex_lattice_automorphic.teichmuller_lifting_and_ramification.N
