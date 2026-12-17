import Proofs.set_independence_hierarchy
import Proofs.separation_degree_bound

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.orbit_independence_and_filtration
open MvPolynomial hiding funext
open matrix_quadratic_form_bounds.F independence_nonvanishing_properties
open scaled_convexity_bound (sub_2 filtration_combination_bound ev)

def homogeneous_polynomial_vanishing_orbit_independence_and_filtration {A ι : Type} (Z : Set A) (k : ℕ) (f : A → ℂ) (z : A → ι → ℂ) : Prop := ∃ P : Polynomial (MvPolynomial ι ℂ), P.Monic ∧
  (∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * k)) ∧ ∀ y ∈ Z, P.eval₂ (eval (z y)) (f y) = 0
def dependent_function_property : Prop := ∀ (A ι : Type) [Fintype ι] (𝓕 : ℕ → Set (A → ℂ)) (Z : Set A) (n : ℕ) (π : A → Fin n → ℂ) (z : A → ι → ℂ)
  (v w : ℕ), fast_growing_structure 𝓕 → integral_domain_on_Z 𝓕 Z → 0 < v → 0 < w → (∀ i, (π · i) ∈ 𝓕 v) → (∀ i, (z · i) ∈ 𝓕 w) → algebraically_independent_homogeneous Z π →
  (∀ f ∈ 𝓕 (w * v), homogeneous_polynomial_vanishing_orbit_independence_and_filtration Z v f z) → ∃ I : Fin n → ι, algebraically_independent_homogeneous Z fun y => z y ∘ I
variable {G A ι : Type} [Group G] {K H : Subgroup G}
theorem finite_transversal (h : K.relIndex H ≠ 0) : ∃ r : Fin (K.relIndex H) → G, (∀ q, r q ∈ H) ∧ (∀ g ∈ H, ∃ q, g * (r q)⁻¹ ∈ K) ∧
    ∀ q q', r q * (r q')⁻¹ ∈ K → q = q' := by
  have e : (H ⧸ K.subgroupOf H) ≃ Fin (K.relIndex H) := Nat.equivFinOfCardPos h
  refine ⟨fun q => ((e.symm q).out : H)⁻¹, fun q => inv_mem (Subtype.mem _), fun g m => ⟨e (QuotientGroup.mk ⟨g, m⟩⁻¹), ?_⟩,
    fun q q' a => e.symm.injective (Quotient.out_equiv_out.1 (QuotientGroup.leftRel_apply.2 (by simpa [Subgroup.mem_subgroupOf] using a)))⟩
  simpa [Subgroup.mem_subgroupOf] using QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk ⟨g, m⟩⁻¹ : H ⧸ K.subgroupOf H)).symm
theorem card_bound_by_relative_index [Fintype ι] (h : K.relIndex H ≠ 0) (g : ι → G) (m : ∀ i, g i ∈ H) (inj : ∀ i j, g i * (g j)⁻¹ ∈ K → i = j) :
    Fintype.card ι ≤ K.relIndex H := by
  obtain ⟨r, -, b, -⟩ := finite_transversal h
  choose q hq using fun i => b _ (m i)
  refine (Fintype.card_le_of_injective q fun i j e => inj i j ?_).trans_eq (Fintype.card_fin _)
  simpa [e, mul_assoc] using mul_mem (hq i) (inv_mem (hq j))
theorem bound_under_scaling (s : Finset G) (h : ∀ g ∈ H, ∃ t ∈ s, g * t⁻¹ ∈ K) : K.relIndex H ≠ 0 ∧ K.relIndex H ≤ s.card := by
  choose t a b using fun q : H ⧸ K.subgroupOf H => h _ (inv_mem q.out.2)
  have i : Function.Injective fun q => (⟨t q, a q⟩ : s) := fun q q' e => Quotient.out_equiv_out.1 (QuotientGroup.leftRel_apply.2 (by
    simpa [Subgroup.mem_subgroupOf, show t q = t q' from congrArg Subtype.val e, mul_assoc] using mul_mem (b q) (inv_mem (b q'))))
  haveI := Finite.of_injective _ i
  exact ⟨Subgroup.index_ne_zero_of_finite, (Nat.card_le_card_of_injective _ i).trans_eq (by simp)⟩
theorem filter_eval_clear_denominator {n : ℕ} (R : MvPolynomial (Fin n) ℂ) : ∃ N, ∃ P : MvPolynomial (Fin (n + 1)) ℂ, P.IsHomogeneous N ∧
    ∀ x, x 0 ≠ 0 → eval x P = x 0 ^ N * eval (fun i => x i.succ / x 0) R := by
  induction R using MvPolynomial.induction_on with
  | C c => exact ⟨0, C c, isHomogeneous_C _ _, by simp⟩
  | add p q a b =>
    obtain ⟨N, P, a, a'⟩ := a
    obtain ⟨M, Q, b, b'⟩ := b
    exact ⟨N + M, P * X 0 ^ M + X 0 ^ N * Q, (a.mul (isHomogeneous_X_pow _ _)).add ((isHomogeneous_X_pow _ _).mul b), fun x h => by
      simp only [map_add, map_mul, map_pow, eval_X, a' x h, b' x h]; ring⟩
  | mul_X p i a =>
    obtain ⟨N, P, a, a'⟩ := a
    exact ⟨N + 1, P * X i.succ, a.mul (isHomogeneous_X _ _), fun x h => by simp only [map_mul, eval_X, a' x h]; field_simp; ring⟩
theorem dimension_bound_dependent_property (matrix_right_inverse : adjoin_range_T) (matrix_left_inverse : subharmonic_constancy) (proj_second_component : domain_regular_axiom) {κ : Type} [Fintype κ] {Ω W : Set A} {θ : A → κ → ℂ} {𝒯} (M : presentation_data_descent_data_frobenius_lifting Ω θ 𝒯)
    (h : is_irreducible_component_irreducible_component_dimension_3 Ω (theta_specialization θ) W) (n : ℕ) : n ≤ dim Ω (theta_specialization θ) W ↔ ∃ I : Fin (n + 1) → κ, algebraically_independent_homogeneous W fun y => θ y ∘ I := by
  have e := fun c m => ((proj_second_component _ _ _ _ _ M).2 W c h m).symm ▸ (matrix_right_inverse _ _ (((matrix_left_inverse _ _ _ _ _ M).2 c).1 W h m).1).1 n
  refine ⟨fun l => ?_, fun ⟨I, a⟩ => (e (I 0) (by_contra fun c => X_ne_zero 0 (a 1 _ (isHomogeneous_X _ _) fun y m => by
    simpa using by_contra fun q => c ⟨y, m, q⟩))).2 ⟨fun i => I i.succ, fun R m => ?_⟩⟩
  · obtain ⟨y, m⟩ := h.2.1
    obtain ⟨c, hc⟩ := Function.ne_iff.1 (M.ne y (subset_from_algebraic_condition h.1 m))
    obtain ⟨j, hj⟩ := (e c ⟨y, m, hc⟩).1 l
    refine ⟨Fin.cons c j, fun d P p z => ?_⟩
    have u : ∀ x : Fin (n + 1) → ℂ, x 0 ≠ 0 → aeval (fun i : Fin n => x i.succ / x 0) (aeval (Fin.cons 1 X : Fin (n + 1) → MvPolynomial (Fin n) ℂ) P) =
        (x 0)⁻¹ ^ d * aeval x P := fun x x0 => by
      rw [comp_aeval_apply, ← etale_subring_valuation.scaled_matrix p]
      exact congrArg (aeval · P) (funext (Fin.cases (by simp [x0]) fun i => by simp [div_eq_inv_mul]))
    have := hj (aeval (Fin.cons 1 X : Fin (n + 1) → _) P) (by
      rintro _ ⟨x, ⟨q, x0⟩, rfl⟩
      rw [aeval_rename]
      exact (u (θ x ∘ Fin.cons c j) x0).trans (mul_eq_zero_of_right _ (z x q)))
    refine (mul_eq_zero.1 (MvPolynomial.funext fun x => ?_)).resolve_left (X_ne_zero 0)
    rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_left]
    intro x0
    have v := u x x0
    rw [this, map_zero] at v
    exact (mul_eq_zero.1 v.symm).resolve_left (pow_ne_zero _ (inv_ne_zero x0))
  · obtain ⟨N, P, p, q⟩ := filter_eval_clear_denominator R
    have := a _ _ ((isHomogeneous_X ℂ 0).mul p) fun y hy => by
      rw [map_mul, eval_X, mul_eq_zero, or_iff_not_imp_left]
      intro x0
      have := m _ ⟨y, ⟨hy, x0⟩, rfl⟩
      rw [aeval_rename] at this
      exact (q _ x0).trans (mul_eq_zero_of_right _ this)
    rw [(mul_eq_zero.1 this).resolve_left (X_ne_zero 0)] at q
    exact MvPolynomial.funext fun v => by simpa using (q (Fin.cons 1 v) (by simp)).symm
theorem dot_product_eval [Fintype ι] {𝓕 : ℕ → Set (A → ℂ)} {B : Set A} {C k : ℕ} {m : ι → ι → A → ℂ} {u : ι → A → ℂ} {y₀ : A} (g : fast_growing_structure 𝓕) (I : integral_domain_on_Z 𝓕 B)
    (hm : ∀ i j, m i j ∈ 𝓕 C) (hu : ∀ i, u i ∈ 𝓕 k) (y0_in_domain_X : y₀ ∈ B) (d : ∀ i j, m i j y₀ = 0 ↔ i ≠ j)
    (z : ∀ y ∈ B, ∀ i, ∑ j, m i j y * u j y = 0) (i : ι) : ∀ y ∈ B, u i y = 0 := by
  classical
  refine integral_domain_on_Z.nz I (etale_subring_valuation.det g hm) ⟨y₀, y0_in_domain_X, ?_⟩ _ _ (hu i) fun y hy => mul_eq_zero.2 (or_iff_not_imp_left.2 fun n =>
    congrFun (Matrix.eq_zero_of_mulVec_eq_zero n (v := fun j => u j y) (funext (z y hy))) i)
  rw [← Matrix.IsDiag.diagonal_diag (A := Matrix.of fun i j => m i j y₀) fun i j n => (d i j).2 n, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun i _ e => (d i i).1 e rfl

variable [MulAction G A]
def galois_span (Δ : Subgroup G) (B : Set A) : Set A := {y | ∃ γ ∈ Δ, ∃ x ∈ B, y = γ • x}
def equivariant_function_space (Ω : Set A) (J : G → A → ℂ) (𝓜 : Subalgebra ℂ (A → ℂ)) (Δ : Subgroup G) (k : ℕ) : Set (A → ℂ) :=
  {f | f ∈ 𝓜 ∧ ∀ γ ∈ Δ, ∀ x ∈ Ω, f (γ • x) = J γ x ^ k * f x}
variable (G A) in
structure structure_equiv_lift where
  Ω : Set A
  Γ : ℕ → Subgroup G
  structure_factorization_bound : ℕ → Set G
  J : G → A → ℂ
  𝓜 : Subalgebra ℂ (A → ℂ)
  r : ℕ → ℕ
  θ : ∀ a, A → Fin (r a) → ℂ
  𝒯 : ∀ a, Finset (Finset (Fin (r a)))
  k : ℕ → ℕ
  mem : ∀ (g : G), ∀ x ∈ Ω, g • x ∈ Ω
  cocycle_property : ∀ g h, ∀ x ∈ Ω, J h x ≠ 0 ∧ J (g * h) x = J g (h • x) * J h x
  anti : Antitone Γ
  bound_membership : ∀ a, ∀ γ ∈ Γ a, γ ∈ structure_factorization_bound 0
  inv : ∀ r, ∀ g ∈ structure_factorization_bound r, g⁻¹ ∈ structure_factorization_bound r
  mul : ∀ r s, ∀ g ∈ structure_factorization_bound r, ∀ h ∈ structure_factorization_bound s, g * h ∈ structure_factorization_bound (r + s)
  all : ∀ g, ∃ r, g ∈ structure_factorization_bound r
  matrix_conjugate : ∀ r a b, a + 2 * r ≤ b → ∀ g ∈ structure_factorization_bound r, ∀ γ ∈ Γ b, g * γ * g⁻¹ ∈ Γ a
  fin : ∀ r a, ∃ s : Finset G, ∀ g ∈ structure_factorization_bound r, ∃ t ∈ s, g * t⁻¹ ∈ Γ a
  free : ∀ γ ∈ Γ 0, ∀ x ∈ Ω, γ • x = x → γ = 1
  monotone_in_R_iterate_growth_monotonicity_3 : ∀ g k, ∀ f ∈ 𝓜, (fun x => f (g • x) / J g x ^ k) ∈ 𝓜
  product_height : ∀ a, homogeneous_eval_condition Ω (θ a) (𝒯 a) (equivariant_function_space Ω J 𝓜 (Γ a)) (k a)
  sep : ∀ a, ∀ x ∈ Ω, ∀ y ∈ Ω, matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (θ a x) (θ a y) → ∃ γ ∈ Γ a, y = γ • x
  n1 : height_bound_implications
  proj_second_component : domain_regular_axiom
theorem subset_of_orbit {B : Set A} : B ⊆ galois_span H B := fun x m => ⟨1, one_mem _, x, m, (one_smul _ _).symm⟩
theorem orbit_invariant {B : Set A} {g : G} {x : A} (h : g ∈ H) (m : x ∈ galois_span H B) : g • x ∈ galois_span H B :=
  let ⟨γ, a, y, b, e⟩ := m; ⟨g * γ, mul_mem h a, y, b, by rw [e, mul_smul]⟩
theorem galois_span_le {B B' : Set A} (l : K ≤ H) (h : B ⊆ galois_span H B') : galois_span K B ⊆ galois_span H B' := by
  rintro _ ⟨γ, a, y, b, rfl⟩; exact orbit_invariant (l a) (h b)
namespace structure_equiv_lift
variable (T : structure_equiv_lift G A) {a b N r k : ℕ} {g h γ : G} {f : A → ℂ} {W B Y : Set A} {x y : A}
abbrev F (a : ℕ) := equivariant_function_space T.Ω T.J T.𝓜 (T.Γ a)
abbrev compatible_subring_structure (a : ℕ) := ring_like_structure_on_relation T.Ω (theta_specialization (T.θ a))
abbrev vector_weight_support (a : ℕ) := is_irreducible_component_irreducible_component_dimension_3 T.Ω (theta_specialization (T.θ a))
abbrev good_dim (a : ℕ) := dim T.Ω (theta_specialization (T.θ a))
def fiber_set_bounded_dependence_structure (g : G) (k : ℕ) (f : A → ℂ) : A → ℂ := fun x => f (g • x) / T.J g x ^ k
theorem pair_well_formed {𝒞 : Set (Set A)} (h : 𝒞.Finite) (c : ∀ Y ∈ 𝒞, T.compatible_subring_structure a Y) : T.compatible_subring_structure a (⋃₀ 𝒞) ∧ ∀ W, T.vector_weight_support a W → W ⊆ ⋃₀ 𝒞 → ∃ Y ∈ 𝒞, W ⊆ Y :=
  (T.n1 _ _ _ (T.proj_second_component _ _ _ _ _ (T.product_height a).product_height.1).1).2.2.1 𝒞 h c
theorem reflection_fixes_v (h : ∀ g ∈ H, g ∈ T.structure_factorization_bound r) (a : ℕ) : (T.Γ a).relIndex H ≠ 0 :=
  let ⟨s, e⟩ := T.fin r a; (bound_under_scaling s fun g m => e g (h g m)).1
variable {T}
theorem slash_cocycle_identity (m : x ∈ T.Ω) : T.fiber_set_bounded_dependence_structure g k f (h • x) = T.J h x ^ k * T.fiber_set_bounded_dependence_structure (g * h) k f x := by
  rw [fiber_set_bounded_dependence_structure, fiber_set_bounded_dependence_structure, (T.cocycle_property g h x m).2, mul_smul, mul_pow]
  have := (T.cocycle_property g h x m).1
  have := (T.cocycle_property g g _ (T.mem h x m)).1
  field_simp
theorem slash_invariant_mod_subgroup (hf : f ∈ T.F a k) (c : γ ∈ T.Γ a) (m : x ∈ T.Ω) : T.fiber_set_bounded_dependence_structure (γ * g) k f x = T.fiber_set_bounded_dependence_structure g k f x := by
  rw [fiber_set_bounded_dependence_structure, fiber_set_bounded_dependence_structure, (T.cocycle_property γ g x m).2, mul_smul, hf.2 γ c _ (T.mem g x m), mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero _ (T.cocycle_property g γ _ (T.mem g x m)).1)]
theorem twisted_translate_conjugation (hf : f ∈ T.F a k) (c : g * γ * h⁻¹ ∈ T.Γ a) (m : x ∈ T.Ω) : T.fiber_set_bounded_dependence_structure g k f (γ • x) = T.J γ x ^ k * T.fiber_set_bounded_dependence_structure h k f x := by
  rw [slash_cocycle_identity m, ← slash_invariant_mod_subgroup (g := h) hf c m, inv_mul_cancel_right]
theorem translate_preserves_function_class (l : g ∈ T.structure_factorization_bound r) (e : a + 2 * r ≤ b) (hf : f ∈ T.F a k) : T.fiber_set_bounded_dependence_structure g k f ∈ T.F b k :=
  ⟨T.monotone_in_R_iterate_growth_monotonicity_3 _ _ _ hf.1, fun γ c _ m => twisted_translate_conjugation hf (T.matrix_conjugate r a b e g l γ c) m⟩
theorem slash_zero_iff (m : x ∈ T.Ω) : T.fiber_set_bounded_dependence_structure g k f x = 0 ↔ f (g • x) = 0 :=
  div_eq_zero_iff.trans (or_iff_left (pow_ne_zero _ (T.cocycle_property g g x m).1))
theorem function_class_monotone (e : a ≤ b) (hf : f ∈ T.F a k) : f ∈ T.F b k := ⟨hf.1, fun γ c => hf.2 γ (T.anti e c)⟩
theorem separation_iff_pointwise : T.compatible_subring_structure a W ↔ W ⊆ T.Ω ∧ ∀ y ∈ T.Ω, y ∉ W → ∃ k, ∃ f ∈ T.F a k, (∀ x ∈ W, f x = 0) ∧ f y ≠ 0 :=
  etale_subring_valuation.separation_property_iff.trans (and_congr_right fun l => forall₃_congr fun y m _ => ⟨fun ⟨f, p, q⟩ => let ⟨_, d⟩ := membership_in_scaled_family (T.product_height a) p; ⟨_, f, d, q⟩,
    fun ⟨k, f, p, q⟩ => let ⟨P, u, v⟩ := over_implies (T.product_height a) p
      ⟨_, ⟨k, P, u, fun _ => trivial, rfl⟩, fun x n => (v x (l n)).1 (q.1 x n), mt (v y m).2 q.2⟩⟩)
theorem orbit_closure_subset (c : T.compatible_subring_structure a W) : galois_span (T.Γ a) W ⊆ W := by
  rintro _ ⟨γ, p, x, m, rfl⟩
  by_contra n
  obtain ⟨k, f, u, v, w⟩ := (separation_iff_pointwise.1 c).2 _ (T.mem γ x (subset_from_algebraic_condition c m)) n
  exact w (by rw [u.2 γ p x (subset_from_algebraic_condition c m), v x m, mul_zero])
theorem fiber_well_defined_on_X (l : g ∈ T.structure_factorization_bound r) (e : a + 2 * r ≤ b) (c : T.compatible_subring_structure a W) : T.compatible_subring_structure b {x | g • x ∈ W} := by
  have s : {x | g • x ∈ W} ⊆ T.Ω := fun x m => inv_smul_smul g x ▸ T.mem _ _ (subset_from_algebraic_condition c m)
  refine separation_iff_pointwise.2 ⟨s, fun y m n => ?_⟩
  obtain ⟨k, f, u, v, w⟩ := (separation_iff_pointwise.1 c).2 _ (T.mem g y m) n
  exact ⟨k, _, translate_preserves_function_class l e u, fun x q => (slash_zero_iff (s q)).2 (v _ q), mt (slash_zero_iff m).1 w⟩
theorem separating_set_monotone (e : a ≤ b) (c : T.compatible_subring_structure a W) : T.compatible_subring_structure b W := by simpa using fiber_well_defined_on_X (T.bound_membership 0 1 (one_mem _)) e c
theorem singleton_orbit_separating (m : x ∈ T.Ω) : T.compatible_subring_structure a (galois_span (T.Γ a) {x}) := by
  refine separation_iff_pointwise.2 ⟨by rintro _ ⟨γ, -, _, rfl, rfl⟩; exact T.mem _ _ m, fun y p n => by_contra fun q => n ?_⟩
  obtain ⟨c, hc⟩ := Function.ne_iff.1 ((T.product_height a).product_height.1.ne y p)
  have e : ∀ i, T.θ a x c * T.θ a y i = T.θ a x i * T.θ a y c := fun i => by_contra fun u => q ⟨_, _,
    (sub_2 (T.product_height a).to_onnf_abbrev _).sub_mem ((sub_2 (T.product_height a).to_onnf_abbrev _).smul_mem (T.θ a x c) ((T.product_height a).product_height.2.2 i))
      ((sub_2 (T.product_height a).to_onnf_abbrev _).smul_mem (T.θ a x i) ((T.product_height a).product_height.2.2 c)), by
      rintro _ ⟨γ, s, _, rfl, rfl⟩
      have := fun i => ((T.product_height a).product_height.2.2 i).2 γ s _ m
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      rw [this, this]; ring, sub_ne_zero.2 u⟩
  have x0 : T.θ a x c ≠ 0 := fun z => (T.product_height a).product_height.1.ne x m (funext fun i =>
    (mul_eq_zero.1 (by rw [← e, z, zero_mul])).resolve_right hc)
  obtain ⟨γ, s, t⟩ := T.sep a x m y p ⟨_, div_ne_zero hc x0, funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff x0, mul_comm, e, mul_comm]⟩
  exact ⟨γ, s, x, rfl, t⟩
theorem evaluate_group_homomorphism_at_point [Fintype ι] (c : T.compatible_subring_structure a Y) (p : ι → A) (m : ∀ i, p i ∈ T.Ω ∧ p i ∉ Y) (inj : ∀ i j, ∀ γ ∈ T.Γ a, p i = γ • p j → i = j) (w : ℕ)
    (w_is_grade_zero : 0 < w) : ∃ C, ∃ χ : ι → A → ℂ, ∀ i, χ i ∈ T.F a (w * C) ∧ (∀ y ∈ Y, χ i y = 0) ∧ ∀ j, χ i (p j) = 0 ↔ i ≠ j := by
  choose d hd using fun i => function_splitting_via_height_and_symmetrization (T.product_height a) (W := {p i}) (T.pair_well_formed (𝒞 := insert Y ((fun j => galois_span (T.Γ a) {p j}) '' {j | j ≠ i})) (Set.toFinite _) (by
    rintro _ (rfl | ⟨j, -, rfl⟩); exacts [c, singleton_orbit_separating (m j).1])).1 (by simpa using (m i).1) fun l => by
    obtain ⟨_, rfl | ⟨j, n, rfl⟩, u⟩ := l rfl
    · exact (m i).2 u
    · obtain ⟨γ, s, _, rfl, t⟩ := u; exact n (inj i j γ s t).symm
  choose χ x1 c0_prime_bound y n0_times_c0_cubed_bound delta_le_v0_times_two_pow_T using fun i => hd i (w * Finset.univ.sup d) ((Finset.le_sup (f := d) (Finset.mem_univ i)).trans
    (Nat.le_mul_of_pos_left _ w_is_grade_zero))
  exact ⟨_, χ, fun i => ⟨mul_left_comm (T.k a) w _ ▸ x1 i, fun y q => c0_prime_bound i y ⟨Y, .inl rfl, q⟩, fun j =>
    ⟨fun z e => delta_le_v0_times_two_pow_T i (by rw [show y i = p i from n0_times_c0_cubed_bound i]; exact e ▸ z), fun n => c0_prime_bound i _ ⟨_, .inr ⟨j, n.symm, rfl⟩, subset_of_orbit rfl⟩⟩⟩⟩
theorem trace [Fintype ι] {ρ : ι → G} (r1 : ∀ q, ρ q ∈ T.Γ a) (r2 : ∀ g ∈ T.Γ a, ∃ q, g * (ρ q)⁻¹ ∈ T.Γ b)
    (minimum_exponential_sum_implies_zero_derivative : ∀ q q', ρ q * (ρ q')⁻¹ ∈ T.Γ b → q = q') (hf : f ∈ T.F b k) : ∑ q, T.fiber_set_bounded_dependence_structure (ρ q) k f ∈ T.F a k := by
  refine ⟨sum_mem fun q _ => T.monotone_in_R_iterate_growth_monotonicity_3 _ _ _ hf.1, fun γ c x m => ?_⟩
  choose e he using fun q => r2 _ (mul_mem (r1 q) c)
  rw [Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
  exact Fintype.sum_bijective e (Finite.injective_iff_bijective.1 fun q q' u => minimum_exponential_sum_implies_zero_derivative q q' (by
    simpa [u, mul_assoc] using mul_mem (he q) (inv_mem (he q')))) _ _ fun q => twisted_translate_conjugation hf (he q) m
theorem orbit_action_injectivity {ρ : ι → G} {β : G} (r1 : ∀ q, β * ρ q * β⁻¹ ∈ T.Γ 0) (l : ∀ γ ∈ T.Γ b, β * γ * β⁻¹ ∈ T.Γ 0)
    (minimum_exponential_sum_implies_zero_derivative : ∀ q q', ρ q * (ρ q')⁻¹ ∈ T.Γ b → q = q') (m : y ∈ T.Ω) (i j : ι) (γ : G) (c : γ ∈ T.Γ b) (e : ρ i • y = γ • ρ j • y) : i = j := by
  have := T.free _ (mul_mem (inv_mem (r1 i)) (mul_mem (l γ c) (r1 j))) _ (T.mem β y m) (by simp [mul_smul, ← e])
  refine minimum_exponential_sum_implies_zero_derivative i j (Set.mem_of_eq_of_mem ?_ c)
  rw [inv_mul_eq_one] at this
  rw [show ρ i = β⁻¹ * (β * ρ i * β⁻¹) * β by group, this]; group
theorem separating_set_translation_correction (e : a ≤ b) (c : T.compatible_subring_structure b B) : T.compatible_subring_structure a (galois_span (T.Γ a) B) ∧ ∀ N r g W, T.vector_weight_support N W → g ∈ T.structure_factorization_bound r → b + 2 * r ≤ N →
    (∀ x ∈ W, g • x ∈ galois_span (T.Γ a) B) → ∃ γ ∈ T.Γ a, ∀ x ∈ W, (γ * g) • x ∈ B := by
  obtain ⟨ρ, r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := finite_transversal (T.reflection_fixes_v (T.bound_membership a) b)
  have u : ∀ x, x ∈ galois_span (T.Γ a) B ↔ ∃ q, ρ q • x ∈ B := fun x => ⟨by
    rintro ⟨γ, p, x, m, rfl⟩
    obtain ⟨q, s⟩ := r2 _ (inv_mem p)
    exact ⟨q, orbit_closure_subset c ⟨_, inv_mem s, x, m, by simp [mul_smul]⟩⟩, fun ⟨q, s⟩ => ⟨_, inv_mem (r1 q), _, s, by simp⟩⟩
  have v := fun N r g (l : g ∈ T.structure_factorization_bound r) (e : b + 2 * r ≤ N) => T.pair_well_formed (a := N) (Set.finite_range fun q => {x | (ρ q * g) • x ∈ B}) (by
    rintro _ ⟨q, rfl⟩; exact fiber_well_defined_on_X (T.mul _ _ _ (T.bound_membership _ _ (r1 q)) _ l) (by omega) c)
  refine ⟨?_, fun N r g W s l e' h => ?_⟩
  · have c' : T.compatible_subring_structure b (galois_span (T.Γ a) B) := by
      convert (v b 0 1 (T.bound_membership 0 1 (one_mem _)) le_rfl).1 using 1
      ext x; simp [u]
    refine separation_iff_pointwise.2 ⟨subset_from_algebraic_condition c', fun y m n => ?_⟩
    obtain ⟨C, χ, x⟩ := evaluate_group_homomorphism_at_point c' (fun q => ρ q • y) (fun q => ⟨T.mem _ _ m, fun z => n (by simpa using orbit_invariant (inv_mem (r1 q)) z)⟩)
      (orbit_action_injectivity (β := 1) (by simpa using fun q => T.anti a.zero_le (r1 q)) (by simpa using fun _ z => T.anti b.zero_le z) minimum_exponential_sum_implies_zero_derivative m) 1 one_pos
    obtain ⟨q, -⟩ := r2 1 (one_mem _)
    refine ⟨_, _, trace r1 r2 minimum_exponential_sum_implies_zero_derivative (x q).1, fun z p => ?_, ?_⟩ <;> rw [Finset.sum_apply]
    · exact Finset.sum_eq_zero fun i _ => (slash_zero_iff (subset_from_algebraic_condition c' p)).2 ((x q).2.1 _ (orbit_invariant (r1 i) p))
    · rw [Finset.sum_eq_single q (fun i _ z => (slash_zero_iff m).2 (((x q).2.2 i).2 z.symm)) (by simp)]
      exact fun z => ((x q).2.2 q).1 ((slash_zero_iff m).1 z) rfl
  · obtain ⟨_, ⟨q, rfl⟩, z⟩ := (v N r g l e').2 W s fun x m =>
      let ⟨q, z⟩ := (u _).1 (h x m); ⟨_, ⟨q, rfl⟩, by simpa [mul_smul] using z⟩
    exact ⟨_, r1 q, z⟩
theorem comp (c : T.compatible_subring_structure a Y) (l : g ∈ T.structure_factorization_bound r) (e : a + 2 * r ≤ N) (s : T.vector_weight_support N W) (h : ∀ x ∈ W, g • x ∈ Y) :
    ∃ C, Maximal (fun C => T.vector_weight_support a C ∧ C ⊆ Y) C ∧ ∀ x ∈ W, g • x ∈ C := by
  obtain ⟨p, q⟩ := (T.n1 _ _ _ (T.proj_second_component _ _ _ _ _ (T.product_height a).product_height.1).1).2.1 Y c
  obtain ⟨_, ⟨C, u, rfl⟩, v⟩ := (T.pair_well_formed (p.image fun C => {x | g • x ∈ C}) (by rintro _ ⟨C, u, rfl⟩; exact fiber_well_defined_on_X l e u.1.1.1)).2 W s
    fun x m => let ⟨C, u, v⟩ := q.subset (h x m); ⟨_, ⟨C, u, rfl⟩, v⟩
  exact ⟨C, u, v⟩
theorem tow (s : T.vector_weight_support a W) (e : a ≤ b) (c : T.compatible_subring_structure b Y) (l : W ⊆ galois_span (T.Γ a) Y) : ∃ B, T.vector_weight_support b B ∧ B ⊆ Y ∧ W ⊆ galois_span (T.Γ a) B := by
  obtain ⟨p, q⟩ := (T.n1 _ _ _ (T.proj_second_component _ _ _ _ _ (T.product_height b).product_height.1).1).2.1 Y c
  obtain ⟨_, ⟨C, u, rfl⟩, v⟩ := (T.pair_well_formed (p.image (galois_span (T.Γ a))) (by rintro _ ⟨C, u, rfl⟩; exact (separating_set_translation_correction e u.1.1.1).1)).2 W s
    fun x m => let ⟨γ, t, y, n, z⟩ := l m; let ⟨C, u, v⟩ := q.subset n; ⟨_, ⟨C, u, rfl⟩, γ, t, y, v, z⟩
  exact ⟨C, u.1.1, u.1.2, v⟩
theorem preimage_orbit_separating (s : T.vector_weight_support N B) (l : g ∈ T.structure_factorization_bound r) (e : a + 2 * r ≤ N) : T.vector_weight_support a (galois_span (T.Γ a) {x | g⁻¹ • x ∈ B}) := by
  have k : ∀ Y, T.compatible_subring_structure a Y → B ⊆ {x | g • x ∈ Y} → galois_span (T.Γ a) {x | g⁻¹ • x ∈ B} ⊆ Y := fun Y c h =>
    (galois_span_le le_rfl fun x m => subset_of_orbit (by simpa using h m)).trans (orbit_closure_subset c)
  refine ⟨(separating_set_translation_correction (by omega) (fiber_well_defined_on_X (T.inv _ _ l) le_rfl s.1)).1, s.2.1.elim fun x m => ⟨g • x, subset_of_orbit (by simpa using m)⟩,
    fun Y Z p q h => (s.2.2 _ _ (fiber_well_defined_on_X l e p) (fiber_well_defined_on_X l e q) fun x m => h (subset_of_orbit (by simpa using m))).imp (k Y p) (k Z q)⟩
theorem separating_set_extension (s : T.vector_weight_support a W) (e : a ≤ b) (m : y ∈ W) : ∃ B, T.vector_weight_support b B ∧ y ∈ B ∧ B ⊆ W ∧ W ⊆ galois_span (T.Γ a) B := by
  obtain ⟨B, p, q, u⟩ := tow s e (separating_set_monotone e s.1) subset_of_orbit
  obtain ⟨γ, c, x, n, rfl⟩ := u m
  exact ⟨_, preimage_orbit_separating p (T.bound_membership _ _ c) le_rfl, subset_of_orbit (by simpa using n), Set.Subset.trans (galois_span_le (T.anti e) fun z v => ⟨γ, c, γ⁻¹ • z, q v, by simp⟩)
    (orbit_closure_subset s.1), u.trans (galois_span_le le_rfl fun z v => ⟨_, inv_mem c, γ • z, subset_of_orbit (by simpa using v), by simp⟩)⟩
end structure_equiv_lift
end almost_complex_lattice_automorphic.lie_adjugation_intertwining.orbit_independence_and_filtration
