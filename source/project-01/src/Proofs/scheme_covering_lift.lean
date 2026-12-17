import Proofs.theta_abelian_heights_2
import Proofs.section_transition_matrix
import Proofs.poly_separation
import Proofs.scheme_section_evaluation_2
import Proofs.vanishing_morphism_equivariant_bijection
set_option autoImplicit false

noncomputable section
namespace theta_abelian_variety_heights.P.tree_node_tree_pullback_submodule
open CategoryTheory AlgebraicGeometry galois_stabilizer_arithmetic vanishing_ideal_cone_geometry Additive
open bounded_height_framework_2.gaussian_theta_transformations (proper_integral_group_scheme)
open bounded_height_framework_2.gaussian_theta_transformations.proper_integral_group_scheme (evaluate_section)
theorem transition_matrix_entry {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens) (s : Γ(Y, U)) : evaluate_section P U s = axiom_bundle.ev P U s := rfl
variable {K : intermediate_field_Q_abelian_variety_classification} {A : proper_integral_group_scheme K} {ι G : Type} (c : affine_cover_data_vanishing_ideal_cone_geometry A.toOver ι)
theorem valuation_comap_exists_bound {R : Type} [Field R] {P : Spec (.of R) ⟶ A.toOver.left} {j : ι} (h : ⊤ ≤ P ⁻¹ᵁ c.U j) : c.tale_point_data P fun i => axiom_bundle.ev P (c.U j) (c.t j i) :=
  have o : axiom_bundle.ev P (c.U j) (c.t j j) = 1 := by rw [c.one, ← transition_matrix_entry, dual_transcendence_basis_transcendence_bounded_freeness.section_eval_when_supported P h, map_one]
  ⟨j, h, (congrArg IsUnit o).mpr isUnit_one, fun i => ((congrArg (· * axiom_bundle.ev P (c.U j) (c.t j i)) o).trans (one_mul _)).symm⟩
def pair_shift {m : ℕ} (σ : Fin m ≃ ι) : cover_data_theta_abelian_variety_heights A m where
  U j := c.U (σ j)
  s j i := c.t (σ j) (σ i)
  cover := (σ.iSup_comp (g := c.U)).trans c.cover
  self _ := c.one _
  inf _ _ := c.inf _ _
  mul R _ _ P i j k h h' := c.mul R (toMul P).left (σ i) (σ j) (σ k) h h'
  inj R _ e P P' j h h' q := by
    have w : (fun i => axiom_bundle.ev (toMul P).left (c.U (σ j)) (c.t (σ j) i)) = fun i => axiom_bundle.ev (toMul P').left (c.U (σ j)) (c.t (σ j) i) := funext (σ.surjective.forall.2 q)
    exact affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.ext (c := c) (e := e) (P := toMul P) (Q := toMul P') (valuation_comap_exists_bound c h) ((congrArg (c.tale_point_data (toMul P').left) w).mpr (valuation_comap_exists_bound c h'))
variable [AddCommGroup G] {x : G → ι → Q} (θ : main_structure_unitary_approximation_setup A ≃+ G) (co : ∀ P : main_structure_unitary_approximation_setup A, c.tale_point_data P.additive_spec_hom_left_component (x (θ P)))
include co
theorem G_base_constant {m : ℕ} (σ : Fin m ≃ ι) (y : main_structure_unitary_approximation_setup A → Fin m → Q) (hy : dual_transcendence_basis_transcendence_bounded_freeness (pair_shift c σ) y) (P : main_structure_unitary_approximation_setup A) : sieve_parameter_conditions (y P) (x (θ P) ∘ σ) := by
  obtain ⟨j, m, e⟩ := hy P
  have ch := affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.fin2_decompose (c := c) (co P) (σ j)
  have u := ch.1.1 m
  exact ⟨(x (θ P) (σ j))⁻¹, inv_ne_zero u.ne_zero, e.trans (funext fun i => (eq_inv_mul_iff_mul_eq₀ u.ne_zero).2 (ch.2 u (σ i)).symm)⟩
theorem ratio_in_field (a : G) (h : CompatibleResidueMapClass K (x a)) : ∃ P, θ (up A P) = a := by
  obtain ⟨y, alg_independent_y, r, poly_f, e⟩ := h
  have h := co (θ.symm a)
  rw [θ.apply_symm_apply] at h
  have h' := (affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.smul (c := c) (y := y) h).2 ⟨(Units.mk0 r poly_f)⁻¹, eq_inv_smul_iff.2 e.symm⟩
  obtain ⟨P, -, w⟩ := affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.subset_lemma (c := c) (RingHom.id K) (algebraMap K Q) (P := (θ.symm a).hom) (x := fun i => ⟨y i, alg_independent_y i⟩) h'
  exact ⟨ofMul P, θ.eq_symm_apply.1 (axiom_bundle.valuation_ring_structure.ext w)⟩
theorem den [Fintype ι] (S : Set (ratio_in_submodule A)) (hS : ∀ b, b ∈ epsilon_closure x (θ '' (up A '' S))) (O : A.toOver.left.Opens) (n : Nonempty O) : ∃ P ∈ S, divisibility_condition_construction_data P O := by
  obtain ⟨z, entry_in_O⟩ := n
  obtain ⟨j, z_mul_J_mem_adjoin⟩ := TopologicalSpace.Opens.mem_iSup.1 (c.cover.ge trivial : z ∈ ⨆ j, c.U j)
  obtain ⟨s, le, root_in_subfield⟩ := (c.regular_add_scalar j).exists_basicOpen_le (V := O) ⟨z, entry_in_O⟩ z_mul_J_mem_adjoin
  obtain ⟨_, ⟨P₀, rfl⟩, sub⟩ := main_conclusion (algebraMap K Q) A.toOver Set.univ _ isClosed_univ (A.toOver.left.basicOpen s).2 ⟨z, trivial, root_in_subfield⟩
  obtain ⟨p, hp⟩ := c.gen j s
  obtain ⟨e, q, hq⟩ := eval_2 (MvPolynomial.map (algebraMap K Q) p) j
  have key : ∀ P : main_structure_unitary_approximation_setup A, q ⬝ᵥ product_powers e (x (θ P)) ≠ 0 ↔ ⊤ ≤ P.additive_spec_hom_left_component ⁻¹ᵁ A.toOver.left.basicOpen s := fun P => by
    have ch := affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.fin2_decompose (c := c) (co P) j
    have w : ⊤ ≤ P.additive_spec_hom_left_component ⁻¹ᵁ c.U j → (q ⬝ᵥ product_powers e (x (θ P)) ≠ 0 ↔ ⊤ ≤ P.additive_spec_hom_left_component ⁻¹ᵁ A.toOver.left.basicOpen s) := fun m =>
      ((hq _).2 _ (ch.1.1 m).ne_zero (ch.2 (ch.1.1 m))).trans ((Eq.congr_left ((MvPolynomial.eval_map _ _ p).trans (hp Q _ P.hom m).symm)).not.trans
        (isUnit_iff_ne_zero.symm.trans (affine_scheme_evaluation.isUnit_iff_nonvanishing m s).symm))
    exact ⟨fun n => (w (ch.1.2 ((hq _).1 n).isUnit)).1 n, fun n => (w (dual_transcendence_basis_transcendence_bounded_freeness.mono P.additive_spec_hom_left_component (A.toOver.left.basicOpen_le s) n)).2 n⟩
  by_contra h
  refine (key (ofMul P₀)).2 (fun y _ => (sub ⟨y, rfl⟩).2) (hS _ e q ?_)
  rintro _ ⟨_, ⟨P, m, rfl⟩, rfl⟩
  by_contra n
  exact h ⟨P, m, (dual_transcendence_basis_transcendence_bounded_freeness.support_equiv_under_algebra_map P O).1 (dual_transcendence_basis_transcendence_bounded_freeness.mono (up A P).additive_spec_hom_left_component le ((key _).1 n))⟩
end theta_abelian_variety_heights.P.tree_node_tree_pullback_submodule

open theta_abelian_variety_heights.P.tree_node_tree_pullback_submodule in
theorem theta_abelian_variety_heights.P.G_base_variable : theta_abelian_variety_heights.equivalence_of_conditions := by
  intro k _ ι G _ _ x L curry_pair iL inj orbit_set_is_closed join_adjoin_refinement ex
  obtain ⟨_, sum_is_type_fn⟩ := H_det_one (L := L) curry_pair.ne curry_pair.add (galois_stabilizer_arithmetic.stabilizer_of_intermediate_field k) (fun g m p w => m _ (iL p w)) inj fun g m a => ex (.ofRingEquiv (f := g) fun z => m z z.2) a
  obtain ⟨⟨X, g, p, i⟩, c, θ, -, co, -⟩ := vanishing_ideal_cone_geometry.group_action_frame.root_manifold_existence (k := k) (x := x) ⟨⟨0⟩, curry_pair.ne, fun a b r e => inj a b ⟨r, fun z => curry_pair.ne a (by rw [e, z, zero_smul]), e⟩, sum_is_type_fn,
    fun y n h => (orbit_set_is_closed y n h).imp fun a u => u.imp fun _ v => v.2, join_adjoin_refinement⟩ (f_is_additive (L := L) curry_pair.ne curry_pair.add)
  let A : bounded_height_framework_2.gaussian_theta_transformations.proper_integral_group_scheme k := ⟨X, g, p, i⟩
  exact ⟨A, pair_shift (A := A) c (Fintype.equivFin ι).symm, θ, (Fintype.equivFin ι).symm, G_base_constant (A := A) c θ co _, ratio_in_field (A := A) c θ co, den (A := A) c θ co⟩
