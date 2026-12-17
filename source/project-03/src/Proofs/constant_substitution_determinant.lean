module
public import Proofs.determinant_transfer_identity
public import Proofs.ring_hom_pairing
public import Proofs.truncated_polynomial_ring
public import Proofs.artin_hasse_symmetry
public import Proofs.frobenius_splitting
public import Proofs.kaehler_derivation_frobenius
public import Proofs.frobenius_lifting_descent_2
public import Proofs.frobenius_expansion_implication

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
open descent_data_frobenius_lifting Matrix

namespace joint_coordinate_properties

section Slot
variable {k : Type} [Field k] {𝒮 : graded_ring_data k} {T : Type} [CommRing T] [Algebra k T] (M : auxiliary_polynomial_system_height_bound_transcendence 𝒮 T)

private theorem determinant_formula_constant_substitution_determinant_identities (l : rational_approximation_data 𝒮) (ω : M.polynomial_dual_number_geometry.triple_from_pair) : build_triple M l ω =
    ((Matrix.of fun i j : Option (Fin 𝒮.rank) =>
      M.dual_number_component_extraction.form (l.2 i) (j.elim 0 fun b => M.polynomial_dual_number_geometry.derivation_map_descent_data_morphisms_pole_submodules (M.dual_number_component_extraction.func (l.1 b)))).updateCol none
      fun i => M.dual_number_component_extraction.form (l.2 i) ω).det := by
  unfold build_triple
  congr 1
  ext i j
  cases j <;> simp [Matrix.updateCol_apply]

private def as_linear_map (l : rational_approximation_data 𝒮) : M.polynomial_dual_number_geometry.triple_from_pair →ₗ[T] T where
  toFun := build_triple M l
  map_add' ω ω' := by
    rw [determinant_formula_constant_substitution_determinant_identities, determinant_formula_constant_substitution_determinant_identities, determinant_formula_constant_substitution_determinant_identities, ← Matrix.det_updateCol_add]
    congr 2
    ext i
    simp
  map_smul' t ω := by
    rw [determinant_formula_constant_substitution_determinant_identities, determinant_formula_constant_substitution_determinant_identities, RingHom.id_apply, smul_eq_mul, ← Matrix.det_updateCol_smul]
    congr 2
    ext i
    simp

private theorem additive_constant_substitution_determinant_identities (l : rational_approximation_data 𝒮) (ω ω' : M.polynomial_dual_number_geometry.triple_from_pair) : build_triple M l (ω + ω') = build_triple M l ω + build_triple M l ω' :=
  (as_linear_map M l).map_add ω ω'

private theorem evaluation_smul_admissible_structure_main_existence (l : rational_approximation_data 𝒮) (t : T) (ω : M.polynomial_dual_number_geometry.triple_from_pair) : build_triple M l (t • ω) = t * build_triple M l ω :=
  (as_linear_map M l).map_smul t ω

private theorem finite_sum_constant_substitution_determinant_identities (l : rational_approximation_data 𝒮) {κ : Type} (s : Finset κ) (ω : κ → M.polynomial_dual_number_geometry.triple_from_pair) :
    build_triple M l (∑ i ∈ s, ω i) = ∑ i ∈ s, build_triple M l (ω i) :=
  map_sum (as_linear_map M l) ω s

private theorem vanishes_on_special_element (l : rational_approximation_data 𝒮) (z : M.polynomial_dual_number_geometry.degree_submodule 𝒮.order) :
    build_triple M l (M.polynomial_dual_number_geometry.derivation_map_descent_data_morphisms_pole_submodules z) = 0 := by
  have h := M.unit_valued_at_one (fun j => ((finSuccEquiv 𝒮.rank) j).elim z fun b => M.dual_number_component_extraction.func (l.1 b))
    (fun i => l.2 ((finSuccEquiv 𝒮.rank) i))
  rw [build_triple, ← Matrix.det_submatrix_equiv_self (finSuccEquiv 𝒮.rank).symm.symm]
  convert h using 2
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Equiv.symm_symm]
  cases (finSuccEquiv 𝒮.rank) j <;> rfl

end Slot

private theorem determinant_cramer_identity {B E : Type} [CommRing B] {g : ℕ} (η : E → Fin g → B) (D : (Fin g → E) → B)
    (det_bound_divisibility : ∀ I, (Matrix.of fun i => η (I i)).det = D I) (I : Fin g → E) (e : E) (a : Fin g) :
    D I * η e a = ∑ j, D (Function.update I j e) * η (I j) a := by
  have h := congrFun (Matrix.mulVec_cramer (Matrix.of fun i => η (I i))ᵀ (η e)) a
  rw [Matrix.det_transpose, det_bound_divisibility] at h
  rw [← smul_eq_mul, ← Pi.smul_apply, ← h, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, Matrix.cramer_apply, Matrix.updateCol_transpose, Matrix.det_transpose, ← det_bound_divisibility]
  refine congrArg₂ (· * ·) (congrArg Matrix.det ?_) rfl
  ext i b
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.updateRow_apply, hij, Function.update_of_ne hij]

private theorem localization_away_equality {A : Type} [CommRing A] {s : Set A} (hs : Ideal.span s = ⊤)
    {u v : A} (h : ∀ c ∈ s, algebraMap A (Localization.Away c) u = algebraMap A _ v) : u = v :=
  Localization.algebraMap_injective_of_span_eq_top s hs (funext fun c => h c c.2)

section subalgebra_extension_existence
variable {p g n n' : ℕ} {ι B S R K σ : Type} [CommRing B] [CommRing S] [CommRing R]
  [CommRing K] [Algebra B S] [Algebra R K] {𝒟 : geometric_setup_linear_recurrence_and_polynomial_bounds g n n' ι B S R K}

private theorem frobenius_congruence_expansion [Fact p.Prime] [CharP R p] [CharP K p] [Fintype σ]
    [DecidableEq σ] (h_frame_nonvanishing_2 : frobenius_splitting_identities) (hT : matrix_power_module_relation) {f' : σ → B} {W' : B}
    (F' : kaehler_derivation_splitting ℤ f' W') {δ : B → R} {cone_vectors : Fin g → 𝒟.triple_from_pair} {h_param_14 : σ → Fin g → 𝒟.triple_from_pair}
    (hδ : p_derivative_structure p 𝒟.base 1 δ) (hF' : 𝒟.frobenius_congruence_condition_descent_data_frobenius_lifting p F' δ cone_vectors h_param_14) {ε : R} {j : B → R}
    {cone_plus_vector : Fin g → 𝒟.triple_from_pair} (hj : p_derivative_structure p 𝒟.base ε j) (h_frobenius_split : 𝒟.frobenius_splitting_condition p ε j cone_plus_vector) (a : Fin g) :
    ∃ z : 𝒟.degree_submodule n, 𝒟.base W' ^ p • cone_plus_vector a =
      ε • cone_vectors a + ∑ s, j (f' s) • h_param_14 s a + 𝒟.derivation_map_descent_data_morphisms_pole_submodules z := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨-, -, -, -, h_frobenius_defect_eq⟩ := h_frame_nonvanishing_2 p B R σ f' W' F' 𝒟.base δ hδ
  obtain ⟨z, hz⟩ := hT p g n n' ι B S R K B S R K (Option σ) 𝒟 𝒟 (.Le_refl 𝒟)
    (Option.elim · (𝒟.base W' ^ p) fun _ => 0)
    (Option.elim · (F'.frobenius_defect p 𝒟.base δ) (F'.frobenius_part_power p 𝒟.base))
    (Option.elim · cone_vectors h_param_14) ε j cone_plus_vector (Option.elim · ε fun s => j (f' s)) (𝒟.base W' ^ p)
    (fun i => by cases i <;> simp [hF'.1, hF'.2]) h_frobenius_split.Le_refl
    (by simp [geometric_setup_linear_recurrence_and_polynomial_bounds.morphism_of_descent_data.Le_refl, Fintype.sum_option, mul_comm])
    (fun b => by
      simpa [geometric_setup_linear_recurrence_and_polynomial_bounds.morphism_of_descent_data.Le_refl, Fintype.sum_option] using
        h_frobenius_defect_eq R (.id R) ε j (by rwa [RingHom.id_comp]) b) a
  refine ⟨z, ?_⟩
  simp only [geometric_setup_linear_recurrence_and_polynomial_bounds.morphism_of_descent_data.push_identity_descent_data_morphisms_pole_submodules] at hz
  simpa [geometric_setup_linear_recurrence_and_polynomial_bounds.morphism_of_descent_data.Le_refl, Fintype.sum_option, Matrix.one_apply, ite_pow, zero_pow hp] using hz

end subalgebra_extension_existence

private theorem weighted_sum_exchange_identity {A G τ : Type} [CommRing A] [Fintype G] [Fintype τ] (w w' : A) (c : G → A)
    (S₀ S₀' : G → A) (S S' : τ → G → A) (d d' b₀ : τ → A) (b : τ → τ → A)
    (h₀ : ∀ a, w' * S₀ a = w * S₀' a + ∑ s, b₀ s * S' s a)
    (h : ∀ i a, w' * S i a = ∑ s, b i s * S' s a)
    (hd : ∀ s, w * d' s = b₀ s + ∑ i, d i * b i s) :
    w' * (∑ a, c a * S₀ a + ∑ i, (∑ a, c a * S i a) * d i) =
      w * (∑ a, c a * S₀' a + ∑ s, (∑ a, c a * S' s a) * d' s) := by
  have hrw : ∀ (U₀ : G → A) (U : τ → G → A) (e : τ → A),
      ∑ a, c a * U₀ a + ∑ i, (∑ a, c a * U i a) * e i = ∑ a, c a * (U₀ a + ∑ i, e i * U i a) := by
    intro U₀ U e
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hrw, hrw, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_left_comm, mul_left_comm w]
  congr 1
  have e1 : ∀ i, w' * (d i * S i a) = d i * ∑ s, b i s * S' s a := fun i => by rw [mul_left_comm, h]
  have e2 : ∀ s, w * (d' s * S' s a) = (b₀ s + ∑ i, d i * b i s) * S' s a := fun s => by
    rw [← mul_assoc, hd]
  rw [mul_add, h₀, Finset.mul_sum, mul_add, Finset.mul_sum]
  simp only [e1, e2, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, add_assoc]
  congr 2
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {p : ℕ} [hp : Fact p.Prime] {k E Θ : Type} [Field k] [CharP k p] [Fintype E] [DecidableEq E]
  [Fintype Θ] {𝒮 : graded_ring_data k}

private theorem coord_power_p_relation {T : Type} [CommRing T] [Nontrivial T] [Algebra k T] (M : auxiliary_polynomial_system_height_bound_transcendence 𝒮 T)
    {Λ : lambda_data 𝒮.Base E Θ 𝒮.dim} (η : lifted_frame_data M Λ) (l : rational_approximation_data 𝒮) (ϖ : Fin 𝒮.dim → M.polynomial_dual_number_geometry.triple_from_pair)
    (I : Fin 𝒮.dim → E) (e : E) :
    M.coord (𝒮.red (Λ.D I)) ^ p * weighted_determinant_sum M p l (η.η e) ϖ =
      ∑ j, M.coord (𝒮.red (Λ.D (Function.update I j e))) ^ p * weighted_determinant_sum M p l (η.η (I j)) ϖ := by
  have : CharP T p := charP_of_injective_algebraMap (algebraMap k T).injective p
  have hc : ∀ a, M.coord (𝒮.red (Λ.D I)) ^ p * M.polynomial_dual_number_geometry.base (η.η e a) ^ p =
      ∑ j, M.coord (𝒮.red (Λ.D (Function.update I j e))) ^ p * M.polynomial_dual_number_geometry.base (η.η (I j) a) ^ p := by
    intro a
    have h := congrArg (frobenius T p ∘ M.polynomial_dual_number_geometry.base)
      (determinant_cramer_identity η.η (fun I => algebraMap _ _ (Λ.D I)) η.det_eq I e a)
    simp only [Function.comp_apply, map_mul, map_sum] at h
    simpa only [frobenius_def, M.base_eq_coord] using h
  simp only [weighted_determinant_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_assoc, hc a, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

variable {𝒜 : extended_polynomial_valuation_conditions 𝒮} {Λ : lambda_data 𝒮.Base E Θ 𝒮.dim} {η : admissible_structure_admissible_structure_main_existence 𝒜 Λ}
  {P₀ : rational_approximation_data 𝒮 → 𝒮.Frame → E → 𝒮.Red} {P : rational_approximation_data 𝒮 → 𝒮.Frame → E → 𝒮.Coord → 𝒮.Red}

private theorem jacobian_pth_power_identity (hD : algebra_has_derivations η p P₀ P) : determinant_expansion_condition Λ p P₀ P := by
  obtain ⟨δ₀, chosen_elem, ϖ, -, -, h_varpi⟩ := hD.1
  have e₀ := fun l f e => (h_varpi l f e).1
  have e₁ := fun l f e => (h_varpi l f e).2
  intro l f e I
  refine ⟨𝒜.cochain_map_injective ?_, fun i => 𝒜.cochain_map_injective ?_⟩
  · simp only [map_mul, map_pow, map_sum, e₀]
    exact coord_power_p_relation 𝒜.gen η.gen l (chosen_elem f) I e
  · simp only [map_mul, map_pow, map_sum, e₁]
    exact coord_power_p_relation 𝒜.gen η.gen l (ϖ f i) I e

private theorem jacobian_pth_power_localization_eq (hD : algebra_has_derivations η p P₀ P) {A : Type} [CommRing A] (x : 𝒮.Red →+* A)
    (δ : 𝒮.Base → A) (hδ : p_derivative_structure p (x.comp 𝒮.red) 1 δ) (c : A) (a : 𝒜.Index)
    (y : 𝒜.Loc a →+* Localization.Away c) (hy : ∀ w, y ((𝒜.loc a).coord w) = algebraMap A _ (x w))
    (l : rational_approximation_data 𝒮) (f f' : 𝒮.Frame) (e : E) :
    algebraMap A (Localization.Away c) (x (𝒮.red (𝒮.jacobian f')) ^ p *
        (x (P₀ l f e) + ∑ i, x (P l f e i) * δ (𝒮.frame f i))) =
      algebraMap A (Localization.Away c) (x (𝒮.red (𝒮.jacobian f)) ^ p *
        (x (P₀ l f' e) + ∑ i, x (P l f' e i) * δ (𝒮.frame f' i))) := by
  nontriviality Localization.Away c
  have := y.domain_nontrivial
  have : CharP (𝒜.Loc a) p := charP_of_injective_algebraMap (algebraMap k _).injective p
  have : CharP (Localization.Away c) p := (CharP.charP_iff_prime_eq_zero hp.out).2 <| by
    rw [← map_natCast y, CharP.cast_eq_zero, map_zero]
  have : CharP (𝒜.loc a).Total p := charP_of_injective_ringHom (𝒜.loc a).polynomial_dual_number_geometry.injective p
  have := (𝒜.loc a).formally_smooth_2
  obtain ⟨δ', h_delta_prime_bound, group_morphism_eq_of_hom_eq⟩ := implication_b_to_lifting_holds (main_result_placeholder_trivial artin_schreier_axioms_hold) p 𝒮.Base
    (𝒜.loc a).poly_system_type (Localization.Away c) (y.comp (𝒜.loc a).polynomial_dual_number_geometry.base) 1
    (fun t => algebraMap A _ (δ t)) <| by
      convert hδ.map (algebraMap A (Localization.Away c)) using 2
      · ext t; simp [(𝒜.loc a).base_eq_coord, hy]
      · exact (map_one _).symm
  obtain ⟨δ₀, chosen_elem, ϖ, hδ₀, hF, h_varpi⟩ := hD.2 a
  have h_frame_nonvanishing_2 := frobenius_splitting_hypotheses_main kaehler_derivation_extension_descent_data_frobenius_lifting_2
  have hT := xi_implies_transport_condition_descent_data_frobenius_lifting (trivial_implication_frobenius_expansion kaehler_derivation_extension_descent_data_frobenius_lifting_2)
  obtain ⟨hb, valuation_bound_estimate_discriminant_solution_decomposition, -, -, -⟩ := h_frame_nonvanishing_2 p _ _ _ _ _ ((𝒜.loc a).comm_ring_polynomial_derivative_structure f) (𝒜.loc a).polynomial_dual_number_geometry.base δ₀ hδ₀
  obtain ⟨-, -, -, -, h_frobenius_defect_eq⟩ := h_frame_nonvanishing_2 p _ _ _ _ _ ((𝒜.loc a).comm_ring_polynomial_derivative_structure f) (𝒜.loc a).polynomial_dual_number_geometry.base δ₀ hδ₀
  have h₀ : ∀ b, y ((𝒜.loc a).polynomial_dual_number_geometry.base (algebraMap _ _ (𝒮.jacobian f'))) ^ p *
      y (build_triple (𝒜.loc a) l (chosen_elem f b)) = y ((𝒜.loc a).polynomial_dual_number_geometry.base (algebraMap _ _ (𝒮.jacobian f))) ^ p *
      y (build_triple (𝒜.loc a) l (chosen_elem f' b)) + ∑ s, y (((𝒜.loc a).comm_ring_polynomial_derivative_structure f).frobenius_defect p (𝒜.loc a).polynomial_dual_number_geometry.base δ₀
        (algebraMap _ _ (𝒮.frame f' s))) * y (build_triple (𝒜.loc a) l (ϖ f' s b)) := fun b => by
    obtain ⟨z, hz⟩ := frobenius_congruence_expansion h_frame_nonvanishing_2 hT ((𝒜.loc a).comm_ring_polynomial_derivative_structure f') hδ₀ (hF f') hb (hF f).1 b
    have := congrArg (fun ω => y (build_triple (𝒜.loc a) l ω)) hz
    simpa only [additive_constant_substitution_determinant_identities, evaluation_smul_admissible_structure_main_existence, finite_sum_constant_substitution_determinant_identities, vanishes_on_special_element, add_zero, map_mul, map_pow, map_add,
      map_sum] using this
  have h₁ : ∀ i b, y ((𝒜.loc a).polynomial_dual_number_geometry.base (algebraMap _ _ (𝒮.jacobian f'))) ^ p *
      y (build_triple (𝒜.loc a) l (ϖ f i b)) = ∑ s, y (((𝒜.loc a).comm_ring_polynomial_derivative_structure f).frobenius_part_power p (𝒜.loc a).polynomial_dual_number_geometry.base i
        (algebraMap _ _ (𝒮.frame f' s))) * y (build_triple (𝒜.loc a) l (ϖ f' s b)) := fun i b => by
    obtain ⟨z, hz⟩ := frobenius_congruence_expansion h_frame_nonvanishing_2 hT ((𝒜.loc a).comm_ring_polynomial_derivative_structure f') hδ₀ (hF f') (valuation_bound_estimate_discriminant_solution_decomposition i)
      ((hF f).2 i) b
    have := congrArg (fun ω => y (build_triple (𝒜.loc a) l ω)) hz
    simpa only [additive_constant_substitution_determinant_identities, evaluation_smul_admissible_structure_main_existence, finite_sum_constant_substitution_determinant_identities, vanishes_on_special_element, add_zero, zero_mul, zero_add, map_mul,
      map_pow, map_add, map_sum, map_zero] using this
  have hd : ∀ s, y ((𝒜.loc a).polynomial_dual_number_geometry.base (algebraMap _ _ (𝒮.jacobian f))) ^ p *
      δ' (algebraMap _ _ (𝒮.frame f' s)) = y (((𝒜.loc a).comm_ring_polynomial_derivative_structure f).frobenius_defect p (𝒜.loc a).polynomial_dual_number_geometry.base δ₀
        (algebraMap _ _ (𝒮.frame f' s))) + ∑ i, δ' (algebraMap _ _ (𝒮.frame f i)) *
        y (((𝒜.loc a).comm_ring_polynomial_derivative_structure f).frobenius_part_power p (𝒜.loc a).polynomial_dual_number_geometry.base i (algebraMap _ _ (𝒮.frame f' s))) :=
    fun s => by simpa only [one_mul] using h_frobenius_defect_eq _ y 1 δ' h_delta_prime_bound (algebraMap _ _ (𝒮.frame f' s))
  have e₀ := fun l f e => (h_varpi l f e).1
  have e₁ := fun l f e => (h_varpi l f e).2
  simp only [map_mul, map_pow, map_add, map_sum, ← hy, e₀, e₁, ← (𝒜.loc a).base_eq_coord, ← group_morphism_eq_of_hom_eq, weighted_determinant_sum]
  exact weighted_sum_exchange_identity _ _ _ _ _ _ _ _ _ _ _ h₀ h₁ hd

end joint_coordinate_properties

open joint_coordinate_properties in
public theorem main_jacobian_pth_power_theorem : joint_coordinate_properties := by
  intro p _ k E Θ _ _ _ _ _ _ 𝒮 𝒜 Λ η _ P₀ P hD
  refine ⟨jacobian_pth_power_identity hD, fun A _ x δ hx hδ l f f' e => ?_⟩
  obtain ⟨s, hs, hc⟩ := hx
  refine localization_away_equality hs fun c hcs => ?_
  obtain ⟨a, y, hy⟩ := hc c hcs
  exact jacobian_pth_power_localization_eq hD x δ hδ c a y hy l f f' e

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
