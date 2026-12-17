module
public import Proofs.sl2_matrix_entries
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

theorem separates_points_by_algebra_maps.units_separated_by_characters (hP : separates_points_by_algebra_maps K P) {z z' : (P ⊗[K] A)ˣ}
    (h : ∀ φ : P →ₐ[K] K, units_map_tensor_push A φ z = units_map_tensor_push A φ z') : z = z' :=
  Units.ext (hP.ext fun φ => by rw [← units_map_tensor_push_coe, ← units_map_tensor_push_coe, h φ])

private theorem transfer [Infinite K]
    (f g : ∀ (R : Type) [CommRing R] [Algebra K R], Rˣ → Rˣ → R → R → R ⊗[K] A)
    (hf : ∀ (R : Type) [CommRing R] [Algebra K R] (φ : span_relation_cone_pairing_decomposition K →ₐ[K] R) s t a b,
      push A φ (f (span_relation_cone_pairing_decomposition K) s t a b) =
        f R (Units.map (φ : span_relation_cone_pairing_decomposition K →* R) s) (Units.map (φ : span_relation_cone_pairing_decomposition K →* R) t) (φ a) (φ b))
    (hg : ∀ (R : Type) [CommRing R] [Algebra K R] (φ : span_relation_cone_pairing_decomposition K →ₐ[K] R) s t a b,
      push A φ (g (span_relation_cone_pairing_decomposition K) s t a b) =
        g R (Units.map (φ : span_relation_cone_pairing_decomposition K →* R) s) (Units.map (φ : span_relation_cone_pairing_decomposition K →* R) t) (φ a) (φ b))
    (hK : ∀ s t a b, f K s t a b = g K s t a b) (R : Type) [CommRing R] [Algebra K R]
    (s t : Rˣ) (a b : R) :
    f R s t a b = g R s t a b := by
  obtain ⟨φ, s', t', a', b', rfl, rfl, rfl, rfl⟩ := exists_lifting_for (K := K) s t a b
  rw [← hf, ← hg]
  exact congrArg _ (is_sl2_valuation_lifts.ext fun ψ => by rw [hf, hg, hK])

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

theorem map_algebra_map_to_tensor (a : K) : (p.eval_exponential_tensor (algebraMap K R a) : R ⊗[K] A) = 1 ⊗ₜ (p.e a).1 := by
  rw [eval_exponential_tensor, p.minimal_poly_degree_equals_height, TensorProduct.tmul_sum]
  exact Finset.sum_congr rfl fun l _ => by
    rw [← map_pow, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

theorem map_scalar_to_tensor (a : K) : (p.eval_exponential_tensor a : K ⊗[K] A) = 1 ⊗ₜ (p.e a).1 := p.map_algebra_map_to_tensor (R := K) a

private theorem e_zero_is_one : p.e 0 = 1 := by simpa using p.embed_add_preserves_relation 0 0

theorem map_zero_to_tensor : (p.eval_exponential_tensor (0 : R) : R ⊗[K] A) = 1 := by
  rw [← map_zero (algebraMap K R), map_algebra_map_to_tensor, e_zero_is_one]
  rfl

theorem map_add_is_mul [Infinite K] (a b : R) : (p.eval_exponential_tensor (a + b) : R ⊗[K] A) = p.eval_exponential_tensor a * p.eval_exponential_tensor b :=
  transfer (fun _ _ _ _ _ a b => p.eval_exponential_tensor (a + b)) (fun _ _ _ _ _ a b => p.eval_exponential_tensor a * p.eval_exponential_tensor b)
    (fun _ _ _ φ _ _ a b => by rw [push_algebraMap_equivocation, map_add])
    (fun _ _ _ φ _ _ a b => by rw [map_mul, push_algebraMap_equivocation, push_algebraMap_equivocation])
    (fun _ _ a b => by
      rw [map_scalar_to_tensor, map_scalar_to_tensor, map_scalar_to_tensor, p.embed_add_preserves_relation, Units.val_mul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul])
    R 1 1 a b

def stdBasis_x [Infinite K] (α : R) : (R ⊗[K] A)ˣ :=
  ⟨p.eval_exponential_tensor α, p.eval_exponential_tensor (-α), by rw [← p.map_add_is_mul, add_neg_cancel, p.map_zero_to_tensor],
    by rw [← p.map_add_is_mul, neg_add_cancel, p.map_zero_to_tensor]⟩

variable [Infinite K]
@[simp] theorem unit_of_embedding_val (α : R) : (p.stdBasis_x α).1 = p.eval_exponential_tensor α := rfl
theorem unit_of_embedding_mul (a b : R) : p.stdBasis_x (a + b) = p.stdBasis_x a * p.stdBasis_x b := Units.ext (p.map_add_is_mul a b)
theorem unit_natural_in_phi (φ : P →ₐ[K] R) (α : P) : units_map_tensor_push A φ (p.stdBasis_x α) = p.stdBasis_x (φ α) :=
  Units.ext (by rw [units_map_tensor_push_coe, unit_of_embedding_val, unit_of_embedding_val, push_algebraMap_equivocation])
theorem unit_of_scalar_is_const (a : K) : p.stdBasis_x (algebraMap K R a) = const R (p.e a) :=
  Units.ext (by rw [unit_of_embedding_val, units_const_include_right_coe, map_algebra_map_to_tensor])
theorem const_eq_exponential_embedding_units (a : K) : p.stdBasis_x a = const K (p.e a) :=
  Units.ext (by rw [unit_of_embedding_val, units_const_include_right_coe, map_scalar_to_tensor])
end exponential_valuation_structure

def commutator_like_product {G : Type} [Group G] (u v : R → G) (t : Rˣ) : G := u t * v (-(t⁻¹ : Rˣ)) * u t

theorem eq_sl2_valuation_lifts {F G : Type} [Field F] [Group G] (u v : F → G) (t : Fˣ) :
    weyl_element u v t = commutator_like_product u v t := by
  simp [weyl_element, commutator_like_product]

theorem sl2_eq_of_matrix_eq {g h : SpecialLinearGroup (Fin 2) R} (e : (g : Matrix (Fin 2) (Fin 2) R) = h) :
    g = h := Subtype.ext e
theorem lower_triangular_matrix (a : R) : (special_linear_group_lower_triangular a : Matrix (Fin 2) (Fin 2) R) = !![1, 0; a, 1] := rfl
theorem upper_triangular_matrix (a : R) : (upper_unipotent_probabilistic_independence_bounds a : Matrix (Fin 2) (Fin 2) R) = !![1, a; 0, 1] := rfl
theorem matrix_form_sl2_valuation_lifts_2 (t : Rˣ) :
    (diag_embed_units t : Matrix (Fin 2) (Fin 2) R) = !![((t⁻¹ : Rˣ) : R), 0; 0, (t : R)] := rfl

private theorem sl2_mul_entry_sl2_valuation_lifts (g k : SpecialLinearGroup (Fin 2) R) (i j : Fin 2) :
    ((g * k : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) i j =
      (g : Matrix (Fin 2) (Fin 2) R) i 0 * (k : Matrix (Fin 2) (Fin 2) R) 0 j +
        (g : Matrix (Fin 2) (Fin 2) R) i 1 * (k : Matrix (Fin 2) (Fin 2) R) 1 j := by
  change (g.1 * k.1) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

theorem add_mul_sl2_valuation_lifts_2 (a b : R) : special_linear_group_lower_triangular (a + b) = special_linear_group_lower_triangular a * special_linear_group_lower_triangular b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2_mul_entry_sl2_valuation_lifts, lower_triangular_matrix]

theorem add_mul_sl2_valuation_lifts_3 (a b : R) : upper_unipotent_probabilistic_independence_bounds (a + b) = upper_unipotent_probabilistic_independence_bounds a * upper_unipotent_probabilistic_independence_bounds b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2_mul_entry_sl2_valuation_lifts, upper_triangular_matrix, add_comm]

theorem sl2_map_sl2_valuation_lifts_2 (f : P →+* R) (a : P) : SpecialLinearGroup.map f (special_linear_group_lower_triangular a) = special_linear_group_lower_triangular (f a) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lower_triangular_matrix, SpecialLinearGroup.map_apply_coe]

theorem sl2_map_sl2_valuation_lifts_3 (f : P →+* R) (a : P) : SpecialLinearGroup.map f (upper_unipotent_probabilistic_independence_bounds a) = upper_unipotent_probabilistic_independence_bounds (f a) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper_triangular_matrix, SpecialLinearGroup.map_apply_coe]

theorem matrix_form_sl2_valuation_lifts_3 (t : Rˣ) :
    ((commutator_like_product special_linear_group_lower_triangular upper_unipotent_probabilistic_independence_bounds t : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      !![0, -((t⁻¹ : Rˣ) : R); (t : R), 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [commutator_like_product, sl2_mul_entry_sl2_valuation_lifts, lower_triangular_matrix, upper_triangular_matrix]

theorem commute_a (t : Rˣ) (a : R) :
    commutator_like_product special_linear_group_lower_triangular upper_unipotent_probabilistic_independence_bounds t * special_linear_group_lower_triangular a = upper_unipotent_probabilistic_independence_bounds (-a * (t⁻¹ : Rˣ) ^ 2) * commutator_like_product special_linear_group_lower_triangular upper_unipotent_probabilistic_independence_bounds t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2_mul_entry_sl2_valuation_lifts, matrix_form_sl2_valuation_lifts_3, lower_triangular_matrix, upper_triangular_matrix]
  linear_combination (-((t⁻¹ : Rˣ) * a)) * t.inv_mul

theorem commute_b (t : Rˣ) (b : R) :
    commutator_like_product special_linear_group_lower_triangular upper_unipotent_probabilistic_independence_bounds t * upper_unipotent_probabilistic_independence_bounds b = special_linear_group_lower_triangular (-(t ^ 2 * b)) * commutator_like_product special_linear_group_lower_triangular upper_unipotent_probabilistic_independence_bounds t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2_mul_entry_sl2_valuation_lifts, matrix_form_sl2_valuation_lifts_3, lower_triangular_matrix, upper_triangular_matrix]
  linear_combination (-((t : R) * b)) * t.mul_inv

theorem times_inv_eq (t : Rˣ) : commutator_like_product special_linear_group_lower_triangular upper_unipotent_probabilistic_independence_bounds t * (commutator_like_product special_linear_group_lower_triangular upper_unipotent_probabilistic_independence_bounds 1)⁻¹ = diag_embed_units t := by
  rw [mul_inv_eq_iff_eq_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2_mul_entry_sl2_valuation_lifts, matrix_form_sl2_valuation_lifts_3, matrix_form_sl2_valuation_lifts_2]

theorem mul_sl2_valuation_lifts (s t : Rˣ) : diag_embed_units (s * t) = diag_embed_units s * diag_embed_units t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2_mul_entry_sl2_valuation_lifts, matrix_form_sl2_valuation_lifts_2, mul_comm]

structure homogeneous_eval_membership_relation (K A : Type) [Field K] [Ring A] [Algebra K A] where
  ρ : SpecialLinearGroup (Fin 2) K →* Aˣ
  u : exponential_valuation_structure K A
  v : exponential_valuation_structure K A
  eval_eq_rho : ∀ a, u.e a = ρ (special_linear_group_lower_triangular a)
  eval_eq_rho_2 : ∀ a, v.e a = ρ (upper_unipotent_probabilistic_independence_bounds a)

namespace homogeneous_eval_membership_relation
variable [Infinite K] (r : homogeneous_eval_membership_relation K A)

def n₀ (t : Rˣ) : (R ⊗[K] A)ˣ := commutator_like_product r.u.stdBasis_x r.v.stdBasis_x t

theorem n0_map_units (φ : P →ₐ[K] R) (t : Pˣ) :
    units_map_tensor_push A φ (r.n₀ t) = r.n₀ (Units.map (φ : P →* R) t) := by
  simp [n₀, commutator_like_product, exponential_valuation_structure.unit_natural_in_phi, Units.coe_map_inv]

theorem n_zero_of_base_field_unit (t : Kˣ) : r.n₀ t = const K (r.ρ (commutator_like_product special_linear_group_lower_triangular upper_unipotent_probabilistic_independence_bounds t)) := by
  simp only [n₀, commutator_like_product, exponential_valuation_structure.const_eq_exponential_embedding_units, r.eval_eq_rho, r.eval_eq_rho_2, map_mul]

theorem n0_commute (t : Rˣ) (a : R) : r.n₀ t * r.u.stdBasis_x a = r.v.stdBasis_x (-a * (t⁻¹ : Rˣ) ^ 2) * r.n₀ t :=
  Units.ext <| transfer (fun _ _ _ _ t a _ => (r.n₀ t * r.u.stdBasis_x a).1)
    (fun R _ _ _ t a _ => (r.v.stdBasis_x (-a * (t⁻¹ : Rˣ) ^ 2) * r.n₀ t).1)
    (fun _ _ _ φ _ t a _ => by rw [← units_map_tensor_push_coe, map_mul, r.n0_map_units, r.u.unit_natural_in_phi])
    (fun _ _ _ φ _ t a _ => by
      rw [← units_map_tensor_push_coe, map_mul, r.n0_map_units, r.v.unit_natural_in_phi]
      simp)
    (fun _ t a _ => by
      rw [r.n_zero_of_base_field_unit, r.u.const_eq_exponential_embedding_units, r.v.const_eq_exponential_embedding_units, r.eval_eq_rho, r.eval_eq_rho_2]
      simp only [← map_mul, commute_a])
    R 1 t a 0

theorem n0_t_commute (t : Rˣ) (b : R) : r.n₀ t * r.v.stdBasis_x b = r.u.stdBasis_x (-(t ^ 2 * b)) * r.n₀ t :=
  Units.ext <| transfer (fun _ _ _ _ t b _ => (r.n₀ t * r.v.stdBasis_x b).1)
    (fun _ _ _ _ t b _ => (r.u.stdBasis_x (-(t ^ 2 * b)) * r.n₀ t).1)
    (fun _ _ _ φ _ t b _ => by rw [← units_map_tensor_push_coe, map_mul, r.n0_map_units, r.v.unit_natural_in_phi])
    (fun _ _ _ φ _ t b _ => by
      rw [← units_map_tensor_push_coe, map_mul, r.n0_map_units, r.u.unit_natural_in_phi]
      simp)
    (fun _ t b _ => by
      rw [r.n_zero_of_base_field_unit, r.u.const_eq_exponential_embedding_units, r.v.const_eq_exponential_embedding_units, r.eval_eq_rho, r.eval_eq_rho_2]
      simp only [← map_mul, commute_b])
    R 1 t b 0

def h₀ (t : Rˣ) : (R ⊗[K] A)ˣ := r.n₀ t * (r.n₀ 1)⁻¹

theorem h0_algebra_map_compat (φ : P →ₐ[K] R) (t : Pˣ) :
    units_map_tensor_push A φ (r.h₀ t) = r.h₀ (Units.map (φ : P →* R) t) := by
  simp [h₀, n0_map_units]

theorem h0_of_K_is_const (t : Kˣ) : r.h₀ t = const K (r.ρ (diag_embed_units t)) := by
  simp only [h₀, n_zero_of_base_field_unit, ← map_inv, ← map_mul, times_inv_eq]

theorem h0_multiplicative_commutator_unit_maps_3 (s t : Rˣ) : r.h₀ (s * t) = r.h₀ s * r.h₀ t :=
  Units.ext <| transfer (fun _ _ _ s t _ _ => (r.h₀ (s * t)).1)
    (fun _ _ _ s t _ _ => (r.h₀ s * r.h₀ t).1)
    (fun _ _ _ φ s t _ _ => by rw [← units_map_tensor_push_coe, r.h0_algebra_map_compat, map_mul])
    (fun _ _ _ φ s t _ _ => by rw [← units_map_tensor_push_coe, map_mul, r.h0_algebra_map_compat, r.h0_algebra_map_compat])
    (fun s t _ _ => by rw [h0_of_K_is_const, h0_of_K_is_const, h0_of_K_is_const, mul_sl2_valuation_lifts, map_mul, map_mul])
    R s t 0 0

theorem h0_tensor_expansion (I : Finset ℤ) (w : ℤ → ℤ) (π : ℤ → A)
    (h : ∀ t : Kˣ, (r.ρ (diag_embed_units t)).1 = ∑ i ∈ I, (t : K) ^ w i • π i) (t : Rˣ) :
    (r.h₀ t).1 = ∑ i ∈ I, ((t ^ w i : Rˣ) : R) ⊗ₜ π i :=
  transfer (fun _ _ _ _ t _ _ => (r.h₀ t).1)
    (fun R _ _ _ t _ _ => ∑ i ∈ I, ((t ^ w i : Rˣ) : R) ⊗ₜ π i)
    (fun _ _ _ φ _ t _ _ => by rw [← units_map_tensor_push_coe, r.h0_algebra_map_compat])
    (fun _ _ _ φ _ t _ _ => by
      simp only [map_sum, push_tmul, ← map_zpow, Units.coe_map, MonoidHom.coe_coe])
    (fun _ t _ _ => by
      rw [h0_of_K_is_const, units_const_include_right_coe, h t, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← TensorProduct.smul_tmul, smul_eq_mul, mul_one, Units.val_zpow_eq_zpow_val])
    R 1 t 0 0

theorem rep_ratfunc_extension (F : Type) [Field F] [Algebra K F] :
    ∃ ϱ : SpecialLinearGroup (Fin 2) F →* (F ⊗[K] A)ˣ, (∀ a, ϱ (special_linear_group_lower_triangular a) = r.u.stdBasis_x a) ∧
      (∀ b, ϱ (upper_unipotent_probabilistic_independence_bounds b) = r.v.stdBasis_x b) ∧ (∀ t, ϱ (diag_embed_units t) = r.h₀ t) ∧
      ∀ g, ϱ (SpecialLinearGroup.map (algebraMap K F) g) = const F (r.ρ g) := by
  have hw : ∀ t : Fˣ, weyl_element r.u.stdBasis_x r.v.stdBasis_x (t : F) = r.n₀ t := fun t => eq_sl2_valuation_lifts _ _ t
  obtain ⟨ϱ, hl, hu⟩ := exists_homomorphism_extending_u_v (F := F) r.u.stdBasis_x r.v.stdBasis_x r.u.unit_of_embedding_mul r.v.unit_of_embedding_mul
    (fun t ht a => by
      rw [← Units.val_mk0 ht, hw, r.n0_commute]
      simp [div_eq_mul_inv])
    (fun t ht b => by rw [← Units.val_mk0 ht, hw, r.n0_t_commute])
    (fun s hs t ht => by
      rw [← Units.val_mk0 hs, ← Units.val_mk0 ht, ← Units.val_one, ← Units.val_mul]
      simp only [hw]
      exact (r.h0_multiplicative_commutator_unit_maps_3 _ _).symm)
  have hd : ∀ t, ϱ (diag_embed_units t) = r.h₀ t := fun t => by
    simp [← times_inv_eq, commutator_like_product, hl, hu, h₀, n₀]
  refine ⟨ϱ, hl, hu, hd, fun g => DFunLike.congr_fun
    (MonoidHom.eq_of_eqOn_dense (sl2_generated_by_elementary_over_local_ring_probabilistic_independence_bounds_3 (A := K))
      (f := ϱ.comp (SpecialLinearGroup.map (algebraMap K F))) (g := (const F).comp r.ρ) ?_) g⟩
  rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
  · simp [sl2_map_sl2_valuation_lifts_2, hl, r.u.unit_of_scalar_is_const, r.eval_eq_rho]
  · simp [sl2_map_sl2_valuation_lifts_3, hu, r.v.unit_of_scalar_is_const, r.eval_eq_rho_2]
end homogeneous_eval_membership_relation
end entropy_decomposition_determinant.probabilistic_independence_bounds.sl2_valuation_lifts
