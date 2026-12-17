import Proofs.theta_function_lattice_3
import Proofs.computable_function_closure
import Proofs.additive_spec_hom
import Proofs.complex_exp_fundamentals

namespace sigma_decomposition_and_lattice

open galois_stabilizer_arithmetic vanishing_ideal_cone_geometry ring_automorphism_lifting.K Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → Type} [∀ i, Fintype (n i)]
  [∀ i, DecidableEq (n i)]

def frobenius_complement_map (i : ι) : pair_of_rational_vectors (Σ i, n i) →ₗ[ℚ] pair_of_rational_vectors (n i) :=
  (LinearMap.funLeft ℚ ℚ (Sigma.mk i)).prodMap (LinearMap.funLeft ℚ ℚ (Sigma.mk i))

def piSum_of_families (a : ∀ i, pair_of_rational_vectors (n i)) : pair_of_rational_vectors (Σ i, n i) := (fun x => (a x.1).1 x.2, fun x => (a x.1).2 x.2)

def sigma_component {R : Type} (x : (Σ i, n i) → R) (i : ι) : n i → R := fun t => x ⟨i, t⟩

def sigma_pair_component {R : Type} (a : ((Σ i, n i) → R) × ((Σ i, n i) → R)) (i : ι) : (n i → R) × (n i → R) :=
  (sigma_component a.1 i, sigma_component a.2 i)

omit [DecidableEq ι] [∀ i, DecidableEq (n i)] in
theorem dot_product_sigma_decomp {R : Type} [CommRing R] (x y : (Σ i, n i) → R) :
    x ⬝ᵥ y = ∑ i, sigma_component x i ⬝ᵥ sigma_component y i := Fintype.sum_sigma _

omit [∀ i, DecidableEq (n i)] in
theorem block_diagonal_matvec_component_sigma_decomposition_and_lattice {R : Type} [CommRing R] (A : ∀ i, Matrix (n i) (n i) R) (x : (Σ i, n i) → R) (i) :
    sigma_component (blockDiagonal' A *ᵥ x) i = A i *ᵥ sigma_component x i := by
  funext t
  change blockDiagonal' A ⟨i, t⟩ ⬝ᵥ x = _
  rw [dot_product_sigma_decomp, Finset.sum_eq_single i (fun i' _ c => ?_) (by simp)]
  · exact congrArg (· ⬝ᵥ _) (funext fun s => blockDiagonal'_apply_eq _ _ _ _)
  · exact (congrArg (· ⬝ᵥ _) (funext fun s => blockDiagonal'_apply_ne _ _ _ c.symm)).trans
      (zero_dotProduct _)

section
variable {Ω : ∀ i, Matrix (n i) (n i) ℂ}

omit [∀ i, DecidableEq (n i)] in
theorem block_diagonal_quadratic_form_component (a : V (Σ i, n i)) (i) :
    sigma_component (affine_transform (blockDiagonal' Ω) a) i = affine_transform (Ω i) (sigma_pair_component a i) :=
  congrArg (· + embed_real_to_complex_complex_exponential_fundamentals (sigma_component a.2 i)) (block_diagonal_matvec_component_sigma_decomposition_and_lattice Ω (embed_real_to_complex_complex_exponential_fundamentals a.1) i)

omit [∀ i, DecidableEq (n i)] in
theorem block_diagonal_preserves_property_sigma_decomposition_and_lattice (h : ∀ i, symmetric_positive_definite_imaginary (Ω i)) : symmetric_positive_definite_imaginary (blockDiagonal' Ω) := by
  have s : (blockDiagonal' Ω).IsSymm := by
    rw [IsSymm, blockDiagonal'_transpose]
    simp only [fun i => (h i).1.eq]
  refine ⟨s, .of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.2 (s.map _)) fun x hx => ?_⟩
  obtain ⟨⟨i, t⟩, hi⟩ := Function.ne_iff.1 hx
  rw [blockDiagonal'_map _ _ Complex.zero_im, star_trivial, dot_product_sigma_decomp]
  simp only [block_diagonal_matvec_component_sigma_decomposition_and_lattice]
  exact Finset.sum_pos' (fun i _ => (h i).2.posSemidef.dotProduct_mulVec_nonneg _)
    ⟨i, Finset.mem_univ _, (h i).2.dotProduct_mulVec_pos (Function.ne_iff.2 ⟨t, hi⟩)⟩

end

theorem multiplicative_map_sum_to_product {k κ : Type} [Field k] {m : Type} [Fintype m] [DecidableEq m] {r : ℕ} {E : ℚ → k}
    {θ : pair_of_rational_vectors m → k} (h : theta_function_axiomatization r E θ) (s : Finset κ) (t : κ → ℚ) :
    E (∑ i ∈ s, t i) = ∏ i ∈ s, E (t i) := by
  have h0 : E 0 = 1 := by
    have := h.add 0 1
    rw [zero_add, h.one] at this
    linear_combination this
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, h.add, ih]

theorem sigma_type_fundamental_identities (a b : pair_of_rational_vectors (Σ i, n i)) (x : ∀ i, pair_of_rational_vectors (n i)) : (∀ i, frobenius_complement_map i (piSum_of_families x) = x i) ∧
    (piSum_of_families fun i => frobenius_complement_map i a) = a ∧ alternating_dot_product a b = ∑ i, alternating_dot_product (frobenius_complement_map i a) (frobenius_complement_map i b) ∧
      (a ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry _ ↔ ∀ i, frobenius_complement_map i a ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry _) := by
  refine ⟨fun _ => rfl, rfl, ?_, ?_⟩
  · simp only [alternating_dot_product, dot_product_sigma_decomp, ← Finset.sum_sub_distrib]
    rfl
  · simp only [vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, true_imp_iff,
      Sigma.forall, forall_and]
    rfl

theorem bilinear_form_sigma_decomp (a b : pair_of_rational_vectors (Σ i, n i)) : alternating_dot_product a b = ∑ i, alternating_dot_product (frobenius_complement_map i a) (frobenius_complement_map i b) :=
  (sigma_type_fundamental_identities a b 0).2.2.1

theorem membership_sigma_iff_fiberwise {a : pair_of_rational_vectors (Σ i, n i)} : a ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry _ ↔ ∀ i, frobenius_complement_map i a ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry _ :=
  (sigma_type_fundamental_identities a a 0).2.2.2

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] in
theorem sigma_extensionality {a b : pair_of_rational_vectors (Σ i, n i)} (h : ∀ i, frobenius_complement_map i a = frobenius_complement_map i b) : a = b :=
  congrArg piSum_of_families (funext h)

def block_diagonal_linear_map_sigma_decomposition_and_lattice (U : ∀ i, pair_of_rational_vectors (n i) →ₗ[ℚ] pair_of_rational_vectors (n i)) : pair_of_rational_vectors (Σ i, n i) →ₗ[ℚ] pair_of_rational_vectors (Σ i, n i) where
  toFun a := piSum_of_families fun i => U i (frobenius_complement_map i a)
  map_add' a b := sigma_extensionality fun i => by rw [map_add]; exact (U i ∘ₗ frobenius_complement_map i).map_add a b
  map_smul' c a := sigma_extensionality fun i => by rw [map_smul]; exact (U i ∘ₗ frobenius_complement_map i).map_smul c a

noncomputable def matrix_add_monoid_hom {m : Type} [Fintype m] [DecidableEq m] (Ω : Matrix m m ℂ) :
    pair_of_rational_vectors m →+ m → ℂ :=
  AddMonoidHom.mk' (fun a => affine_transform Ω (replace_form a)) fun a b => by
    rw [← omega_form_additive]
    congr 1
    ext <;> simp [replace_form]

end sigma_decomposition_and_lattice
