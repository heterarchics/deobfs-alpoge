module

public import Proofs.sl2_matrix_fundamentals
public import Proofs.tensor_dual_base_change

@[expose] public section

open scoped TensorProduct BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.sl2_valuation_lifts
open Matrix
variable {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
variable {P R : Type} [CommRing P] [Algebra K P] [CommRing R] [Algebra K R]

def units_map_tensor_push (A : Type) [Ring A] [Algebra K A] (φ : P →ₐ[K] R) : (P ⊗[K] A)ˣ →* (R ⊗[K] A)ˣ :=
  Units.map (push A φ : P ⊗[K] A →* R ⊗[K] A)

def const (R : Type) [CommRing R] [Algebra K R] : Aˣ →* (R ⊗[K] A)ˣ :=
  Units.map ((Algebra.TensorProduct.includeRight : A →ₐ[K] R ⊗[K] A) : A →* R ⊗[K] A)

@[simp] theorem units_map_tensor_push_coe (φ : P →ₐ[K] R) (z : (P ⊗[K] A)ˣ) : (units_map_tensor_push A φ z).1 = push A φ z.1 := rfl
@[simp] theorem units_const_include_right_coe (a : Aˣ) : (const (K := K) R a).1 = (1 : R) ⊗ₜ a.1 := rfl

theorem separates_points_by_algebra_maps.units_injective_from_algebra_maps (hP : separates_points_by_algebra_maps K P) {z z' : (P ⊗[K] A)ˣ} (h : ∀ φ : P →ₐ[K] K, units_map_tensor_push A φ z = units_map_tensor_push A φ z') : z = z' :=
  Units.ext (hP.ext fun φ => congrArg Units.val (h φ))

structure exponential_valuation_structure (K A : Type) [Field K] [Ring A] [Algebra K A] where
  N : ℕ
  U : ℕ → A
  e : K → Aˣ
  embed_add_preserves_relation : ∀ a b, e (a + b) = e a * e b
  minimal_poly_degree_equals_height : ∀ a, (e a).1 = ∑ l ∈ Finset.range N, a ^ l • U l

namespace exponential_valuation_structure
variable (p : exponential_valuation_structure K A)

def eval_exponential_tensor (α : R) : R ⊗[K] A := ∑ l ∈ Finset.range p.N, (α ^ l) ⊗ₜ p.U l

theorem push_algebraMap_equivocation (φ : P →ₐ[K] R) (α : P) : push A φ (p.eval_exponential_tensor α) = p.eval_exponential_tensor (φ α) := by
  simp [eval_exponential_tensor, map_sum]

theorem embedding_algebraMap_K (a : K) : (p.eval_exponential_tensor (algebraMap K R a) : R ⊗[K] A) = 1 ⊗ₜ (p.e a).1 := by
  rw [p.minimal_poly_degree_equals_height, TensorProduct.tmul_sum, eval_exponential_tensor]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← TensorProduct.smul_tmul, ← map_pow, Algebra.algebraMap_eq_smul_one]

theorem embedding_K_self (a : K) : (p.eval_exponential_tensor a : K ⊗[K] A) = 1 ⊗ₜ (p.e a).1 := p.embedding_algebraMap_K a

theorem embedding_zero_exponential_embedding_units : (p.eval_exponential_tensor (0 : R) : R ⊗[K] A) = 1 := by
  have h : p.e 0 = 1 := by simpa using p.embed_add_preserves_relation 0 0
  have := p.embedding_algebraMap_K (R := R) 0
  rwa [map_zero, h] at this

theorem embedding_add_multiplicative [Infinite K] (a b : R) : (p.eval_exponential_tensor (a + b) : R ⊗[K] A) = p.eval_exponential_tensor a * p.eval_exponential_tensor b := by
  obtain ⟨φ, -, -, a', b', -, -, rfl, rfl⟩ := surj_units_and_elements (K := K) 1 1 a b
  have : (p.eval_exponential_tensor (a' + b') : span_relation_weighted_sum_generators K ⊗[K] A) = p.eval_exponential_tensor a' * p.eval_exponential_tensor b' := away_den_has_separation.ext fun ψ => by
    simp [push_algebraMap_equivocation, embedding_K_self, p.embed_add_preserves_relation]
  simpa [push_algebraMap_equivocation] using congrArg (push A φ) this

def mem_and_inv_mem_implies_reduction_nonzero [Infinite K] (α : R) : (R ⊗[K] A)ˣ :=
  ⟨p.eval_exponential_tensor α, p.eval_exponential_tensor (-α), by rw [← embedding_add_multiplicative, add_neg_cancel, embedding_zero_exponential_embedding_units], by rw [← embedding_add_multiplicative, neg_add_cancel, embedding_zero_exponential_embedding_units]⟩

variable [Infinite K]
@[simp] theorem unit_of_embedding_val (α : R) : (p.mem_and_inv_mem_implies_reduction_nonzero α).1 = p.eval_exponential_tensor α := rfl
theorem unit_of_embedding_mul (a b : R) : p.mem_and_inv_mem_implies_reduction_nonzero (a + b) = p.mem_and_inv_mem_implies_reduction_nonzero a * p.mem_and_inv_mem_implies_reduction_nonzero b := Units.ext (p.embedding_add_multiplicative a b)
theorem unit_pushforward_equivocation (φ : P →ₐ[K] R) (α : P) : units_map_tensor_push A φ (p.mem_and_inv_mem_implies_reduction_nonzero α) = p.mem_and_inv_mem_implies_reduction_nonzero (φ α) := Units.ext (p.push_algebraMap_equivocation φ α)
theorem unit_algebraMap_K (a : K) : p.mem_and_inv_mem_implies_reduction_nonzero (algebraMap K R a) = const R (p.e a) := Units.ext (p.embedding_algebraMap_K a)
theorem unit_K_self (a : K) : p.mem_and_inv_mem_implies_reduction_nonzero a = const K (p.e a) := p.unit_algebraMap_K a
end exponential_valuation_structure

def commutator_like_product {G : Type} [Group G] (u v : R → G) (t : Rˣ) : G := u t * v (-(t⁻¹ : Rˣ)) * u t

theorem field_commutator_like_eq {F G : Type} [Field F] [Group G] (u v : F → G) (t : Fˣ) : weyl_element u v t = commutator_like_product u v t := by
  simp [weyl_element, commutator_like_product]

theorem SL2_fin_injective {g h : SpecialLinearGroup (Fin 2) R} (e : (g : Matrix (Fin 2) (Fin 2) R) = h) : g = h :=
  Subtype.ext e
theorem lower_triangular_matrix (a : R) : (special_linear_group_lower_triangular a : Matrix (Fin 2) (Fin 2) R) = !![1, 0; a, 1] := rfl
theorem upper_triangular_matrix (a : R) : (upper_unipotent_probabilistic_independence_bounds a : Matrix (Fin 2) (Fin 2) R) = !![1, a; 0, 1] := rfl
theorem diag_matrix_representation (t : Rˣ) : (diagonal_unit t : Matrix (Fin 2) (Fin 2) R) = !![((t⁻¹ : Rˣ) : R), 0; 0, (t : R)] := rfl

theorem additive_to_multiplicative_sl2_valuation_lifts_2 (a b : R) : special_linear_group_lower_triangular (a + b) = special_linear_group_lower_triangular a * special_linear_group_lower_triangular b := by
  apply SL2_fin_injective
  simp [lower_triangular_matrix]

theorem additive_to_multiplicative_sl2_valuation_lifts_3 (a b : R) : upper_unipotent_probabilistic_independence_bounds (a + b) = upper_unipotent_probabilistic_independence_bounds a * upper_unipotent_probabilistic_independence_bounds b := by
  apply SL2_fin_injective
  simp [upper_triangular_matrix, add_comm]

theorem map_commutes_sl2_valuation_lifts_2 (f : P →+* R) (a : P) : SpecialLinearGroup.map f (special_linear_group_lower_triangular a) = special_linear_group_lower_triangular (f a) := by
  apply SL2_fin_injective
  change (!![1, 0; a, 1] : Matrix (Fin 2) (Fin 2) P).map f = !![1, 0; f a, 1]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem map_commutes_sl2_valuation_lifts_3 (f : P →+* R) (a : P) : SpecialLinearGroup.map f (upper_unipotent_probabilistic_independence_bounds a) = upper_unipotent_probabilistic_independence_bounds (f a) := by
  apply SL2_fin_injective
  change (!![1, a; 0, 1] : Matrix (Fin 2) (Fin 2) P).map f = !![1, f a; 0, 1]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem matrix_representation_sl2_valuation_lifts (t : Rˣ) : ((commutator_like_product special_linear_group_lower_triangular upper_unipotent_probabilistic_independence_bounds t : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
    !![0, -((t⁻¹ : Rˣ) : R); (t : R), 0] := by
  simp [commutator_like_product, lower_triangular_matrix, upper_triangular_matrix]

theorem conjugation_sl2_valuation_lifts_2 (t : Rˣ) (a : R) :
    commutator_like_product special_linear_group_lower_triangular upper_unipotent_probabilistic_independence_bounds t * special_linear_group_lower_triangular a = upper_unipotent_probabilistic_independence_bounds (-a * (t⁻¹ : Rˣ) ^ 2) * commutator_like_product special_linear_group_lower_triangular upper_unipotent_probabilistic_independence_bounds t := by
  apply SL2_fin_injective
  simp [matrix_representation_sl2_valuation_lifts, lower_triangular_matrix, upper_triangular_matrix, pow_two, mul_assoc, mul_comm a]

theorem conjugation_sl2_valuation_lifts_3 (t : Rˣ) (b : R) :
    commutator_like_product special_linear_group_lower_triangular upper_unipotent_probabilistic_independence_bounds t * upper_unipotent_probabilistic_independence_bounds b = special_linear_group_lower_triangular (-(t ^ 2 * b)) * commutator_like_product special_linear_group_lower_triangular upper_unipotent_probabilistic_independence_bounds t := by
  apply SL2_fin_injective
  have : (t : R) ^ 2 * b * (t⁻¹ : Rˣ) = t * b := by
    rw [pow_two, mul_right_comm, Units.mul_inv_cancel_right]
  simp [matrix_representation_sl2_valuation_lifts, lower_triangular_matrix, upper_triangular_matrix, this]

theorem times_inverse_eq (t : Rˣ) : commutator_like_product special_linear_group_lower_triangular upper_unipotent_probabilistic_independence_bounds t * (commutator_like_product special_linear_group_lower_triangular upper_unipotent_probabilistic_independence_bounds 1)⁻¹ = diagonal_unit t := by
  rw [mul_inv_eq_iff_eq_mul]
  apply SL2_fin_injective
  simp [matrix_representation_sl2_valuation_lifts, diag_matrix_representation]

theorem multiplicative_sl2_valuation_lifts (s t : Rˣ) : diagonal_unit (s * t) = diagonal_unit s * diagonal_unit t := by
  apply SL2_fin_injective
  simp [diag_matrix_representation, mul_comm]

structure homogeneous_eval_membership_relation (K A : Type) [Field K] [Ring A] [Algebra K A] where
  ρ : SpecialLinearGroup (Fin 2) K →* Aˣ
  u : exponential_valuation_structure K A
  v : exponential_valuation_structure K A
  eval_eq_rho : ∀ a, u.e a = ρ (special_linear_group_lower_triangular a)
  eval_eq_rho_2 : ∀ a, v.e a = ρ (upper_unipotent_probabilistic_independence_bounds a)

namespace homogeneous_eval_membership_relation
variable [Infinite K] (r : homogeneous_eval_membership_relation K A)

def n₀ (t : Rˣ) : (R ⊗[K] A)ˣ := commutator_like_product r.u.mem_and_inv_mem_implies_reduction_nonzero r.v.mem_and_inv_mem_implies_reduction_nonzero t

theorem n_zero_compat_algebra_map (φ : P →ₐ[K] R) (t : Pˣ) : units_map_tensor_push A φ (r.n₀ t) = r.n₀ (Units.map (φ : P →* R) t) := by
  simp [n₀, commutator_like_product, exponential_valuation_structure.unit_pushforward_equivocation]

theorem n_zero_of_base_field_unit (t : Kˣ) : r.n₀ t = const K (r.ρ (commutator_like_product special_linear_group_lower_triangular upper_unipotent_probabilistic_independence_bounds t)) := by
  simp only [n₀, commutator_like_product, exponential_valuation_structure.unit_K_self, r.eval_eq_rho, r.eval_eq_rho_2, map_mul]

theorem n_zero_conjugation_u (t : Rˣ) (a : R) : r.n₀ t * r.u.mem_and_inv_mem_implies_reduction_nonzero a = r.v.mem_and_inv_mem_implies_reduction_nonzero (-a * (t⁻¹ : Rˣ) ^ 2) * r.n₀ t := by
  obtain ⟨φ, -, t', a', -, -, rfl, rfl, -⟩ := surj_units_and_elements (K := K) 1 t a 0
  have : r.n₀ t' * r.u.mem_and_inv_mem_implies_reduction_nonzero a' = r.v.mem_and_inv_mem_implies_reduction_nonzero (-a' * (t'⁻¹ : (span_relation_weighted_sum_generators K)ˣ) ^ 2) * r.n₀ t' := away_den_has_separation.units_injective_from_algebra_maps fun ψ => by
    have := congrArg (fun g => const (K := K) K (r.ρ g)) (conjugation_sl2_valuation_lifts_2 (Units.map (ψ : span_relation_weighted_sum_generators K →* K) t') (ψ a'))
    simpa [n_zero_compat_algebra_map, exponential_valuation_structure.unit_pushforward_equivocation, n_zero_of_base_field_unit, exponential_valuation_structure.unit_K_self, r.eval_eq_rho, r.eval_eq_rho_2] using this
  simpa [n_zero_compat_algebra_map, exponential_valuation_structure.unit_pushforward_equivocation] using congrArg (units_map_tensor_push A φ) this

theorem n_zero_conjugation_v (t : Rˣ) (b : R) : r.n₀ t * r.v.mem_and_inv_mem_implies_reduction_nonzero b = r.u.mem_and_inv_mem_implies_reduction_nonzero (-(t ^ 2 * b)) * r.n₀ t := by
  obtain ⟨φ, -, t', b', -, -, rfl, rfl, -⟩ := surj_units_and_elements (K := K) 1 t b 0
  have : r.n₀ t' * r.v.mem_and_inv_mem_implies_reduction_nonzero b' = r.u.mem_and_inv_mem_implies_reduction_nonzero (-(t' ^ 2 * b')) * r.n₀ t' := away_den_has_separation.units_injective_from_algebra_maps fun ψ => by
    have := congrArg (fun g => const (K := K) K (r.ρ g)) (conjugation_sl2_valuation_lifts_3 (Units.map (ψ : span_relation_weighted_sum_generators K →* K) t') (ψ b'))
    simpa [n_zero_compat_algebra_map, exponential_valuation_structure.unit_pushforward_equivocation, n_zero_of_base_field_unit, exponential_valuation_structure.unit_K_self, r.eval_eq_rho, r.eval_eq_rho_2] using this
  simpa [n_zero_compat_algebra_map, exponential_valuation_structure.unit_pushforward_equivocation] using congrArg (units_map_tensor_push A φ) this

def h₀ (t : Rˣ) : (R ⊗[K] A)ˣ := r.n₀ t * (r.n₀ 1)⁻¹

theorem h0_commutes_with_alg_hom (φ : P →ₐ[K] R) (t : Pˣ) : units_map_tensor_push A φ (r.h₀ t) = r.h₀ (Units.map (φ : P →* R) t) := by
  simp [h₀, n_zero_compat_algebra_map]

theorem h0_on_K_units (t : Kˣ) : r.h₀ t = const K (r.ρ (diagonal_unit t)) := by
  simp only [h₀, n_zero_of_base_field_unit, ← times_inverse_eq, map_mul, map_inv]

theorem h0_multiplicative_commutator_unit_maps_2 (s t : Rˣ) : r.h₀ (s * t) = r.h₀ s * r.h₀ t := by
  obtain ⟨φ, s', t', -, -, rfl, rfl, -, -⟩ := surj_units_and_elements (K := K) s t 0 0
  have : r.h₀ (s' * t') = r.h₀ s' * r.h₀ t' := away_den_has_separation.units_injective_from_algebra_maps fun ψ => by
    simp [h0_commutes_with_alg_hom, h0_on_K_units, multiplicative_sl2_valuation_lifts]
  simpa [h0_commutes_with_alg_hom] using congrArg (units_map_tensor_push A φ) this

theorem h0_expansion_formula (I : Finset ℤ) (w : ℤ → ℤ) (π : ℤ → A)
    (h : ∀ t : Kˣ, (r.ρ (diagonal_unit t)).1 = ∑ i ∈ I, (t : K) ^ w i • π i) (t : Rˣ) :
    (r.h₀ t).1 = ∑ i ∈ I, ((t ^ w i : Rˣ) : R) ⊗ₜ π i := by
  obtain ⟨φ, -, t', -, -, -, rfl, -, -⟩ := surj_units_and_elements (K := K) 1 t 0 0
  have hp : ∀ {S : Type} [CommRing S] [Algebra K S] (ψ : span_relation_weighted_sum_generators K →ₐ[K] S),
      push A ψ (∑ i ∈ I, ((t' ^ w i : (span_relation_weighted_sum_generators K)ˣ) : span_relation_weighted_sum_generators K) ⊗ₜ π i) =
        ∑ i ∈ I, ((Units.map (ψ : span_relation_weighted_sum_generators K →* S) t' ^ w i : Sˣ) : S) ⊗ₜ π i := by
    intro S _ _ ψ
    simp only [map_sum, push_tmul, ← map_zpow]
    rfl
  have : (r.h₀ t').1 = ∑ i ∈ I, ((t' ^ w i : (span_relation_weighted_sum_generators K)ˣ) : span_relation_weighted_sum_generators K) ⊗ₜ π i := away_den_has_separation.ext fun ψ => by
    rw [hp, ← units_map_tensor_push_coe, h0_commutes_with_alg_hom, h0_on_K_units, units_const_include_right_coe, h, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← TensorProduct.smul_tmul, Units.val_zpow_eq_zpow_val, smul_eq_mul, mul_one]
  rw [← hp, ← this, ← units_map_tensor_push_coe, h0_commutes_with_alg_hom]

theorem existence_bounded_section (F : Type) [Field F] [Algebra K F] :
    ∃ ϱ : SpecialLinearGroup (Fin 2) F →* (F ⊗[K] A)ˣ, (∀ a, ϱ (special_linear_group_lower_triangular a) = r.u.mem_and_inv_mem_implies_reduction_nonzero a) ∧
      (∀ b, ϱ (upper_unipotent_probabilistic_independence_bounds b) = r.v.mem_and_inv_mem_implies_reduction_nonzero b) ∧ (∀ t, ϱ (diagonal_unit t) = r.h₀ t) ∧
      ∀ g, ϱ (SpecialLinearGroup.map (algebraMap K F) g) = const F (r.ρ g) := by
  have hw : ∀ (t : F) (ht : t ≠ 0), weyl_element r.u.mem_and_inv_mem_implies_reduction_nonzero r.v.mem_and_inv_mem_implies_reduction_nonzero t = r.n₀ (Units.mk0 t ht) := fun t ht =>
    field_commutator_like_eq r.u.mem_and_inv_mem_implies_reduction_nonzero r.v.mem_and_inv_mem_implies_reduction_nonzero (Units.mk0 t ht)
  have hw₁ : weyl_element r.u.mem_and_inv_mem_implies_reduction_nonzero r.v.mem_and_inv_mem_implies_reduction_nonzero (1 : F) = r.n₀ 1 := field_commutator_like_eq r.u.mem_and_inv_mem_implies_reduction_nonzero r.v.mem_and_inv_mem_implies_reduction_nonzero (1 : Fˣ)
  obtain ⟨ϱ, hu, fatou_component⟩ := sl2_rep_extension_exists (F := F) r.u.mem_and_inv_mem_implies_reduction_nonzero r.v.mem_and_inv_mem_implies_reduction_nonzero r.u.unit_of_embedding_mul r.v.unit_of_embedding_mul
    (fun t ht a => by rw [hw t ht, n_zero_conjugation_u]; simp [div_eq_mul_inv])
    (fun t ht b => by rw [hw t ht, n_zero_conjugation_v]; simp)
    (fun s hs t ht => by
      rw [hw s hs, hw t ht, hw _ (mul_ne_zero hs ht), hw₁, Units.mk0_mul]
      exact (r.h0_multiplicative_commutator_unit_maps_2 _ _).symm)
  refine ⟨ϱ, hu, fatou_component, fun t => ?_, fun g => ?_⟩
  · simp only [← times_inverse_eq, h₀, n₀, commutator_like_product, map_mul, map_inv, hu, fatou_component]
  · have := MonoidHom.eq_of_eqOn_dense (sl2_generated_by_elementary_over_local_ring_probabilistic_independence_bounds_2 (A := K))
      (f := ϱ.comp (SpecialLinearGroup.map (algebraMap K F))) (g := (const F).comp r.ρ) (by
        rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
        · simp only [MonoidHom.comp_apply, map_commutes_sl2_valuation_lifts_2, hu, exponential_valuation_structure.unit_algebraMap_K, r.eval_eq_rho]
        · simp only [MonoidHom.comp_apply, map_commutes_sl2_valuation_lifts_3, fatou_component, exponential_valuation_structure.unit_algebraMap_K, r.eval_eq_rho_2])
    exact DFunLike.congr_fun this g
end homogeneous_eval_membership_relation
end entropy_decomposition_determinant.probabilistic_independence_bounds.sl2_valuation_lifts
