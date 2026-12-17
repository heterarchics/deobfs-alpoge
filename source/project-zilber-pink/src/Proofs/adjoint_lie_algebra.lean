import Mathlib
import Proofs.graded_algebra_submonoids

set_option autoImplicit false

namespace almost_complex_lattice_automorphic.algebraic_group_decomposition
open Matrix

variable {n : ℕ} (L : structure_alt_jac n)

theorem ad_matrix_entry (R : Type) [CommRing R] (x : Fin n → R) (k j : Fin n) :
    ad L R x k j = ∑ i, x i * (L.c i k j : R) := by
  simp [ad, Matrix.sum_apply]

theorem ad_additive_algebraic_group_decomposition (R : Type) [CommRing R] (x y : Fin n → R) : ad L R (x + y) = ad L R x + ad L R y := by
  ext k j; simp [ad_matrix_entry, add_mul, Finset.sum_add_distrib]

theorem ad_smul_algebraic_group_decomposition (R : Type) [CommRing R] (a : R) (x : Fin n → R) : ad L R (a • x) = a • ad L R x := by
  ext k j; simp [ad_matrix_entry, Finset.mul_sum, mul_assoc]

theorem ad_annihilates (x : Fin n → ℚ) : ad L ℚ x *ᵥ x = 0 := by
  funext k
  have h1 : (ad L ℚ x *ᵥ x) k = ∑ j, ∑ i, x i * x j * (L.c i k j : ℚ) := by
    simp only [mulVec, dotProduct, ad_matrix_entry, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have h2 : (∑ j, ∑ i, x i * x j * (L.c i k j : ℚ)) = -∑ j, ∑ i, x i * x j * (L.c i k j : ℚ) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [L.alt j i k]; push_cast; ring
  rw [h1, Pi.zero_apply]; linarith

theorem structure_constants_commutator_algebraic_group_decomposition (i j : Fin n) :
    ((L.c i).map (Int.cast : ℤ → ℚ)) * ((L.c j).map (Int.cast : ℤ → ℚ)) -
      ((L.c j).map (Int.cast : ℤ → ℚ)) * ((L.c i).map (Int.cast : ℤ → ℚ)) =
      ∑ k, (L.c i k j : ℚ) • (L.c k).map (Int.cast : ℤ → ℚ) := by
  ext a b
  have h := congrFun (congrFun (L.jac i j) a) b
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply] at h ⊢
  exact_mod_cast h

theorem ad_commutator_is_ad (x y : Fin n → ℚ) :
    ad L ℚ x * ad L ℚ y - ad L ℚ y * ad L ℚ x = ad L ℚ (ad L ℚ x *ᵥ y) := by
  have hx : ad L ℚ x = ∑ i, x i • (L.c i).map (Int.cast : ℤ → ℚ) := rfl
  have hy : ad L ℚ y = ∑ j, y j • (L.c j).map (Int.cast : ℤ → ℚ) := rfl
  have lhs : ad L ℚ x * ad L ℚ y - ad L ℚ y * ad L ℚ x =
      ∑ i, ∑ j, (x i * y j) • (((L.c i).map (Int.cast : ℤ → ℚ)) * ((L.c j).map (Int.cast : ℤ → ℚ)) -
      ((L.c j).map (Int.cast : ℤ → ℚ)) * ((L.c i).map (Int.cast : ℤ → ℚ))) := by
    rw [hx, hy, Finset.sum_mul, Finset.sum_mul]
    simp only [Finset.mul_sum, smul_mul_smul_comm, smul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]
  rw [lhs]
  simp only [structure_constants_commutator_algebraic_group_decomposition, Finset.smul_sum, smul_smul]
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ad_matrix_entry, mulVec, dotProduct, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]; enter [2, j]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.map_apply]; ring

theorem ad_action_additive (x y z : Fin n → ℚ) : ad L ℚ (x + y) *ᵥ z = ad L ℚ x *ᵥ z + ad L ℚ y *ᵥ z := by
  rw [ad_additive_algebraic_group_decomposition, add_mulVec]

theorem ad_action_jacobi_identity (x y z : Fin n → ℚ) :
    ad L ℚ x *ᵥ (ad L ℚ y *ᵥ z) = ad L ℚ (ad L ℚ x *ᵥ y) *ᵥ z + ad L ℚ y *ᵥ (ad L ℚ x *ᵥ z) := by
  rw [← ad_commutator_is_ad, sub_mulVec, mulVec_mulVec, mulVec_mulVec]; abel

def carrier_2 (_L : structure_alt_jac n) : Type := Fin n → ℚ

instance : AddCommGroup (carrier_2 L) := inferInstanceAs (AddCommGroup (Fin n → ℚ))
instance : Module ℚ (carrier_2 L) := inferInstanceAs (Module ℚ (Fin n → ℚ))
instance : FiniteDimensional ℚ (carrier_2 L) := inferInstanceAs (FiniteDimensional ℚ (Fin n → ℚ))

instance : LieRing (carrier_2 L) where
  __ := (inferInstance : AddCommGroup (carrier_2 L))
  bracket x y := (ad L ℚ x *ᵥ y : Fin n → ℚ)
  add_lie x y z := ad_action_additive L x y z
  lie_add x y z := mulVec_add (ad L ℚ x) (y : Fin n → ℚ) z
  lie_self x := ad_annihilates L x
  leibniz_lie x y z := ad_action_jacobi_identity L x y z

instance : LieAlgebra ℚ (carrier_2 L) where
  lie_smul a x y := mulVec_smul (ad L ℚ x) a (y : Fin n → ℚ)

theorem bracket_eq_mul_vec (x y : carrier_2 L) : ⁅x, y⁆ = (ad L ℚ x *ᵥ (y : Fin n → ℚ) : Fin n → ℚ) := rfl

end almost_complex_lattice_automorphic.algebraic_group_decomposition

namespace almost_complex_lattice_automorphic.algebraic_group_decomposition
open Matrix

noncomputable section
variable {n : ℕ} (L : structure_alt_jac n)

theorem to_end_eq_mul_vec (x v : carrier_2 L) :
    LieModule.toEnd ℚ (carrier_2 L) (carrier_2 L) x v = (ad L ℚ x *ᵥ (v : Fin n → ℚ) : Fin n → ℚ) := rfl

def std_basis : Module.Basis (Fin n) ℚ (carrier_2 L) := Pi.basisFun ℚ (Fin n)

theorem std_basis_apply (j : Fin n) : (std_basis L j : Fin n → ℚ) = Pi.single j 1 :=
  Pi.basisFun_apply ℚ (Fin n) j

theorem std_basis_repr_apply (v : carrier_2 L) (i : Fin n) : (std_basis L).repr v i = (v : Fin n → ℚ) i :=
  Pi.basisFun_repr ℚ (Fin n) v i

theorem to_end_matrix_eq_ad (x : carrier_2 L) :
    LinearMap.toMatrix (std_basis L) (std_basis L) (LieModule.toEnd ℚ (carrier_2 L) (carrier_2 L) x) = ad L ℚ x := by
  ext i j
  rw [LinearMap.toMatrix_apply, std_basis_repr_apply, to_end_eq_mul_vec, std_basis_apply]
  simp [mulVec_single]

theorem killing_form_eq_trace_algebraic_group_decomposition (x y : carrier_2 L) :
    killingForm ℚ (carrier_2 L) x y = (ad L ℚ x * ad L ℚ y).trace := by
  rw [killingForm, LieModule.traceForm_apply_apply, LinearMap.trace_eq_matrix_trace ℚ (std_basis L),
    LinearMap.toMatrix_comp (std_basis L) (std_basis L) (std_basis L), to_end_matrix_eq_ad, to_end_matrix_eq_ad]

theorem ad_single_eq_map (R : Type) [CommRing R] (j : Fin n) :
    ad L R (Pi.single j 1) = (L.c j).map (Int.cast : ℤ → R) := by
  ext a b
  simp [ad_matrix_entry, Pi.single_apply]

theorem killing_form_basis_eq_trace (i j : Fin n) :
    transpose_relation L ℚ i j = ((L.c i).map (Int.cast : ℤ → ℚ) * (L.c j).map (Int.cast : ℤ → ℚ)).trace := by
  simp only [transpose_relation, Matrix.of_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply]
  push_cast; rfl

theorem killing_form_basis_vec_dot (x : carrier_2 L) (j : Fin n) :
    killingForm ℚ (carrier_2 L) x (std_basis L j) = ((x : Fin n → ℚ) ᵥ* transpose_relation L ℚ) j := by
  rw [killing_form_eq_trace_algebraic_group_decomposition]
  have : ad L ℚ (std_basis L j : Fin n → ℚ) = (L.c j).map (Int.cast : ℤ → ℚ) := by
    rw [std_basis_apply, ad_single_eq_map]
  rw [this]
  simp only [vecMul, dotProduct, killing_form_basis_eq_trace]
  have hx : ad L ℚ x = ∑ i, (x : Fin n → ℚ) i • (L.c i).map (Int.cast : ℤ → ℚ) := rfl
  rw [hx, Finset.sum_mul, Matrix.trace_sum]
  simp [Matrix.trace_smul]

instance killing_form_is_nondegenerate [Fact ((transpose_relation L ℚ).det ≠ 0)] : LieAlgebra.IsKilling ℚ (carrier_2 L) := by
  constructor
  rw [eq_bot_iff]
  intro x hx
  rw [LieIdeal.mem_killingCompl] at hx
  have boolean_component_weight : (x : Fin n → ℚ) ᵥ* transpose_relation L ℚ = 0 := by
    funext j
    rw [Pi.zero_apply, ← killing_form_basis_vec_dot]
    have h := hx (std_basis L j) (LieSubmodule.mem_top _)
    rwa [LieModule.traceForm_comm] at h
  have h0 : (x : Fin n → ℚ) = 0 := Matrix.eq_zero_of_vecMul_eq_zero (Fact.out) boolean_component_weight
  rw [LieSubmodule.mem_bot]
  exact h0

end
end almost_complex_lattice_automorphic.algebraic_group_decomposition

namespace almost_complex_lattice_automorphic.algebraic_group_decomposition
open Matrix
noncomputable section
variable {n : ℕ} (L : structure_alt_jac n) (S : Set (Fin n))

structure diag_support_condition : Prop where
  diag : ∀ i ∈ S, (L.c i).IsDiag
  iff : ∀ j, j ∈ S ↔ ∀ i ∈ S, L.c i j j = 0

def diag_weighted_sum (j : Fin n) (x : Fin n → ℚ) : ℚ := ∑ i, x i * (L.c i j j : ℚ)

variable [Fact (diag_support_condition L S)]

theorem offdiag_vanishing {x : Fin n → ℚ} (hx : ∀ j ∉ S, x j = 0) (i : Fin n) {j p : Fin n} (hpj : j ≠ p) :
    x i * (L.c i j p : ℚ) = 0 := by
  by_cases hi : i ∈ S
  · rw [((Fact.out : diag_support_condition L S).diag i hi) hpj]; simp
  · rw [hx i hi, zero_mul]

theorem ad_action_formula_algebraic_group_decomposition (x v : Fin n → ℚ) (hx : ∀ j ∉ S, x j = 0) :
    ad L ℚ x *ᵥ v = fun j => diag_weighted_sum L j x * v j := by
  funext j
  simp only [mulVec, dotProduct, ad_matrix_entry, diag_weighted_sum]
  rw [Finset.sum_eq_single j]
  · intro p _ hp
    rw [Finset.sum_mul]
    exact Finset.sum_eq_zero fun i _ => by rw [offdiag_vanishing L S hx i (Ne.symm hp), zero_mul]
  · simp

theorem diag_weighted_sum_vanishes_on_S {x : Fin n → ℚ} (hx : ∀ j ∉ S, x j = 0) {j : Fin n} (hj : j ∈ S) : diag_weighted_sum L j x = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i ∈ S
  · rw [((Fact.out : diag_support_condition L S).iff j).1 hj i hi]; simp
  · rw [hx i hi, zero_mul]

theorem diag_weighted_sum_single_basis {i : Fin n} (j : Fin n) : diag_weighted_sum L j (Pi.single i 1) = L.c i j j := by
  simp [diag_weighted_sum, Pi.single_apply]

def support_subalgebra : LieSubalgebra ℚ (carrier_2 L) where
  carrier := {x | ∀ j ∉ S, (x : Fin n → ℚ) j = 0}
  add_mem' {x y} hx hy j hj := by
    show (x : Fin n → ℚ) j + (y : Fin n → ℚ) j = 0
    rw [hx j hj, hy j hj, add_zero]
  zero_mem' j _ := rfl
  smul_mem' a x hx j hj := by
    show a * (x : Fin n → ℚ) j = 0
    rw [hx j hj, mul_zero]
  lie_mem' {x y} hx hy j hj := by
    have e := congrFun (ad_action_formula_algebraic_group_decomposition L S x y hx) j
    refine e.trans ?_
    show diag_weighted_sum L j x * (y : Fin n → ℚ) j = 0
    rw [hy j hj, mul_zero]

theorem support_subalgebra_mem_iff (x : carrier_2 L) : x ∈ support_subalgebra L S ↔ ∀ j ∉ S, (x : Fin n → ℚ) j = 0 := Iff.rfl

theorem basis_elem_in_support_subalgebra {i : Fin n} (hi : i ∈ S) : std_basis L i ∈ support_subalgebra L S := by
  intro j hj
  rw [std_basis_apply, Pi.single_apply, if_neg (fun h : j = i => hj (by rw [h]; exact hi))]

theorem support_subalgebra_is_abelian (x y : carrier_2 L) (hx : x ∈ support_subalgebra L S) (hy : y ∈ support_subalgebra L S) : ⁅x, y⁆ = 0 := by
  show (ad L ℚ x *ᵥ (y : Fin n → ℚ) : Fin n → ℚ) = 0
  funext j
  have e := congrFun (ad_action_formula_algebraic_group_decomposition L S x y hx) j
  refine e.trans ?_
  show diag_weighted_sum L j x * (y : Fin n → ℚ) j = 0
  by_cases hj : j ∈ S
  · rw [diag_weighted_sum_vanishes_on_S L S hx hj, zero_mul]
  · rw [hy j hj, mul_zero]

instance support_subalgebra_isLieAbelian : IsLieAbelian (support_subalgebra L S) := by
  constructor
  intro x y
  apply Subtype.ext
  exact support_subalgebra_is_abelian L S x y x.2 y.2

instance support_subalgebra_is_Cartan : (support_subalgebra L S).IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := by
    refine le_antisymm (fun x hx => ?_) (LieSubalgebra.le_normalizer _)
    rw [LieSubalgebra.mem_normalizer_iff] at hx
    intro j hj
    have kernel_nonzero : ¬ ∀ i ∈ S, L.c i j j = 0 := fun h => hj (((Fact.out : diag_support_condition L S).iff j).2 h)
    push_neg at kernel_nonzero
    obtain ⟨i, hi, hc⟩ := kernel_nonzero
    have hm := basis_elem_in_support_subalgebra L S hi
    have h1 : ⁅std_basis L i, x⁆ ∈ support_subalgebra L S := by
      first
        | exact hx _ hm
        | (rw [← lie_skew]; exact neg_mem (hx _ hm))
    have h2 : (ad L ℚ (std_basis L i) *ᵥ (x : Fin n → ℚ)) j = 0 := h1 j hj
    have e := congrFun (ad_action_formula_algebraic_group_decomposition L S (std_basis L i) x hm) j
    have h3 : diag_weighted_sum L j (std_basis L i) * (x : Fin n → ℚ) j = 0 := e.symm.trans h2
    have e2 : diag_weighted_sum L j (std_basis L i) = L.c i j j := by rw [std_basis_apply]; exact diag_weighted_sum_single_basis L j
    rw [e2] at h3
    exact (mul_eq_zero.1 h3).resolve_left (by exact_mod_cast hc)

theorem ext_of_coord_eq (u v : carrier_2 L) (h : ∀ k, (u : Fin n → ℚ) k = (v : Fin n → ℚ) k) : u = v := funext h

theorem toEnd_action_formula (x : support_subalgebra L S) (v : carrier_2 L) (k : Fin n) :
    (LieModule.toEnd ℚ (support_subalgebra L S) (carrier_2 L) x v : Fin n → ℚ) k = diag_weighted_sum L k (x : carrier_2 L) * (v : Fin n → ℚ) k :=
  congrFun (ad_action_formula_algebraic_group_decomposition L S (x : carrier_2 L) v x.2) k

theorem toEnd_minus_scalar_annihilates_basis (x : support_subalgebra L S) (j : Fin n) :
    (LieModule.toEnd ℚ (support_subalgebra L S) (carrier_2 L) x - diag_weighted_sum L j (x : carrier_2 L) • 1) (std_basis L j) = 0 := by
  apply ext_of_coord_eq; intro k
  have e := toEnd_action_formula L S x (std_basis L j) k
  have e2 : ((LieModule.toEnd ℚ (support_subalgebra L S) (carrier_2 L) x - diag_weighted_sum L j (x : carrier_2 L) • 1) (std_basis L j) : Fin n → ℚ) k =
      (LieModule.toEnd ℚ (support_subalgebra L S) (carrier_2 L) x (std_basis L j) : Fin n → ℚ) k -
        diag_weighted_sum L j (x : carrier_2 L) * (std_basis L j : Fin n → ℚ) k := rfl
  rw [e2, e, std_basis_apply]
  by_cases hk : k = j
  · subst hk; rw [sub_self]; rfl
  · simp [Pi.single_apply, hk]
    rfl

instance triangularizable_action_on_module : LieModule.IsTriangularizable ℚ (support_subalgebra L S) (carrier_2 L) := by
  constructor
  intro x
  rw [eq_top_iff]
  intro v _
  rw [← (std_basis L).sum_repr v]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  refine Submodule.mem_iSup_of_mem (diag_weighted_sum L j (x : carrier_2 L)) ?_
  rw [Module.End.mem_maxGenEigenspace]
  exact ⟨1, by rw [pow_one]; exact toEnd_minus_scalar_annihilates_basis L S x j⟩

end
end almost_complex_lattice_automorphic.algebraic_group_decomposition

namespace almost_complex_lattice_automorphic.algebraic_group_decomposition
open Matrix
noncomputable section
variable {n : ℕ} (L : structure_alt_jac n) (S : Set (Fin n)) [Fact (diag_support_condition L S)]

theorem end_power_component_formula (x : support_subalgebra L S) (c : ℚ) (j : Fin n) (k : ℕ) (v : carrier_2 L) :
    (((LieModule.toEnd ℚ (support_subalgebra L S) (carrier_2 L) x - c • 1) ^ k) v : Fin n → ℚ) j =
      (diag_weighted_sum L j (x : carrier_2 L) - c) ^ k * (v : Fin n → ℚ) j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    have e2 : ((LieModule.toEnd ℚ (support_subalgebra L S) (carrier_2 L) x - c • 1)
        (((LieModule.toEnd ℚ (support_subalgebra L S) (carrier_2 L) x - c • 1) ^ k) v) : Fin n → ℚ) j =
        (LieModule.toEnd ℚ (support_subalgebra L S) (carrier_2 L) x
          (((LieModule.toEnd ℚ (support_subalgebra L S) (carrier_2 L) x - c • 1) ^ k) v) : Fin n → ℚ) j -
        c * ((((LieModule.toEnd ℚ (support_subalgebra L S) (carrier_2 L) x - c • 1) ^ k) v : carrier_2 L) : Fin n → ℚ) j := rfl
    rw [e2, toEnd_action_formula, ih, pow_succ]
    ring

theorem weight_determined_by_nonzero_component (χ : support_subalgebra L S → ℚ) (v : carrier_2 L) (boolean_component_weight : v ∈ LieModule.genWeightSpace (carrier_2 L) χ)
    (j : Fin n) (hj : (v : Fin n → ℚ) j ≠ 0) (x : support_subalgebra L S) : χ x = diag_weighted_sum L j (x : carrier_2 L) := by
  obtain ⟨k, hk⟩ := (LieModule.mem_genWeightSpace _ _ _).1 boolean_component_weight x
  have h := end_power_component_formula L S x (χ x) j k v
  rw [hk] at h
  have h0 : (diag_weighted_sum L j (x : carrier_2 L) - χ x) ^ k * (v : Fin n → ℚ) j = 0 := h.symm
  by_contra kernel_nonzero
  exact (mul_ne_zero (pow_ne_zero k (sub_ne_zero.2 (Ne.symm kernel_nonzero))) hj) h0

end
end almost_complex_lattice_automorphic.algebraic_group_decomposition

namespace almost_complex_lattice_automorphic.algebraic_group_decomposition
open Matrix
noncomputable section
variable {n : ℕ} (L : structure_alt_jac n) (S : Set (Fin n)) [Fact (diag_support_condition L S)]

theorem basis_vector_in_weight_space (j : Fin n) :
    std_basis L j ∈ LieModule.genWeightSpace (carrier_2 L) (fun x : support_subalgebra L S => diag_weighted_sum L j (x : carrier_2 L)) := by
  rw [LieModule.mem_genWeightSpace]
  intro x
  exact ⟨1, by rw [pow_one]; exact toEnd_minus_scalar_annihilates_basis L S x j⟩

theorem basis_vector_nonzero (j : Fin n) : std_basis L j ≠ 0 := (std_basis L).ne_zero j

def root_weight_def (j : Fin n) : LieModule.Weight ℚ (support_subalgebra L S) (carrier_2 L) :=
  ⟨fun x => diag_weighted_sum L j (x : carrier_2 L), fun h => by
    have := basis_vector_in_weight_space L S j
    rw [h, LieSubmodule.mem_bot] at this
    exact basis_vector_nonzero L j this⟩

theorem root_weight_apply (j : Fin n) (x : support_subalgebra L S) : root_weight_def L S j x = diag_weighted_sum L j (x : carrier_2 L) := rfl

theorem root_weight_nonzero_for_non_S (j : Fin n) (hj : j ∉ S) : (root_weight_def L S j).IsNonZero := by
  intro hz
  have kernel_nonzero : ¬ ∀ i ∈ S, L.c i j j = 0 := fun h => hj (((Fact.out : diag_support_condition L S).iff j).2 h)
  push_neg at kernel_nonzero
  obtain ⟨i, hi, hc⟩ := kernel_nonzero
  have h1 := congrFun hz ⟨std_basis L i, basis_elem_in_support_subalgebra L S hi⟩
  have h2 : diag_weighted_sum L j (std_basis L i) = 0 := h1
  have e : diag_weighted_sum L j (std_basis L i) = L.c i j j := by rw [std_basis_apply]; exact diag_weighted_sum_single_basis L j
  rw [e] at h2
  exact hc (by exact_mod_cast h2)

theorem root_weight_is_root (j : Fin n) (hj : j ∉ S) : root_weight_def L S j ∈ (support_subalgebra L S).root := by
  simpa [LieSubalgebra.root] using root_weight_nonzero_for_non_S L S j hj

theorem nonzero_weight_is_root_algebraic_group_decomposition (ρ : LieModule.Weight ℚ (support_subalgebra L S) (carrier_2 L)) (hρ : ρ.IsNonZero) :
    ∃ j, j ∉ S ∧ ∀ x, ρ x = diag_weighted_sum L j (x : carrier_2 L) := by
  have hex : ∃ v ∈ LieModule.genWeightSpace (carrier_2 L) ρ, v ≠ 0 := by
    by_contra h
    push_neg at h
    exact LieModule.Weight.genWeightSpace_ne_bot _ ρ ((LieSubmodule.eq_bot_iff _).2 h)
  obtain ⟨v, boolean_component_weight, cons_le_sum_pairs⟩ := hex
  have : ∃ j, (v : Fin n → ℚ) j ≠ 0 := by
    by_contra h
    push_neg at h
    exact cons_le_sum_pairs (funext h)
  obtain ⟨j, hj⟩ := this
  have hx := weight_determined_by_nonzero_component L S ρ v boolean_component_weight j hj
  refine ⟨j, fun h_mem_filter_10 => hρ ?_, hx⟩
  funext x
  rw [hx]
  exact diag_weighted_sum_vanishes_on_S L S x.2 h_mem_filter_10

theorem root_weights_injective [Fact ((transpose_relation L ℚ).det ≠ 0)] (i j : Fin n) (hi : i ∉ S)
    (hij : ∀ x : support_subalgebra L S, diag_weighted_sum L i (x : carrier_2 L) = diag_weighted_sum L j (x : carrier_2 L)) : i = j := by
  have h1 := LieAlgebra.IsKilling.finrank_rootSpace_eq_one (root_weight_def L S i) (root_weight_nonzero_for_non_S L S i hi)
  have inverse_right_mul_eq_one : std_basis L i ∈ LieAlgebra.rootSpace (support_subalgebra L S) (root_weight_def L S i) := basis_vector_in_weight_space L S i
  have three_p_pow_j_pos : std_basis L j ∈ LieAlgebra.rootSpace (support_subalgebra L S) (root_weight_def L S i) := by
    have := basis_vector_in_weight_space L S j
    have e : (fun x : support_subalgebra L S => diag_weighted_sum L j (x : carrier_2 L)) = (root_weight_def L S i : support_subalgebra L S → ℚ) :=
      funext fun x => (hij x).symm
    rw [e] at this
    exact this
  have nz : (⟨std_basis L i, inverse_right_mul_eq_one⟩ : LieAlgebra.rootSpace (support_subalgebra L S) (root_weight_def L S i)) ≠ 0 := fun h =>
    basis_vector_nonzero L i (congrArg (fun w : LieAlgebra.rootSpace (support_subalgebra L S) (root_weight_def L S i) => (w : carrier_2 L)) h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ nz).1 h1 ⟨std_basis L j, three_p_pow_j_pos⟩
  have h3 : c * (std_basis L i : Fin n → ℚ) j = (std_basis L j : Fin n → ℚ) j :=
    congrArg (fun w : LieAlgebra.rootSpace (support_subalgebra L S) (root_weight_def L S i) => ((w : carrier_2 L) : Fin n → ℚ) j) hc
  rw [std_basis_apply, std_basis_apply] at h3
  by_contra kernel_nonzero
  simp [Pi.single_apply, Ne.symm kernel_nonzero] at h3

end
end almost_complex_lattice_automorphic.algebraic_group_decomposition

namespace almost_complex_lattice_automorphic.algebraic_group_decomposition
open Matrix
noncomputable section
variable {n : ℕ} (L : structure_alt_jac n) (S : Set (Fin n)) [Fact (diag_support_condition L S)] [Fact ((transpose_relation L ℚ).det ≠ 0)]

abbrev killing_root_system := LieAlgebra.IsKilling.rootSystem (support_subalgebra L S)

variable (b : (killing_root_system L S).Base)

theorem killing_roots_linearly_independent : LinearIndependent ℚ (fun i : b.support => (killing_root_system L S).root i) := b.linearIndepOn_root

theorem zero_weight_implies_zero_linear (χ : LieModule.Weight ℚ (support_subalgebra L S) (carrier_2 L)) (hχ : ¬ χ.IsNonZero) :
    χ.toLinear = 0 :=
  LinearMap.ext fun x => by
    rw [LieModule.Weight.toLinear_apply]
    exact congrFun (not_not.1 hχ) x

theorem roots_span_dual : ⊤ ≤ Submodule.span ℚ (Set.range (fun i : b.support => (killing_root_system L S).root i)) := by
  rw [← LieAlgebra.IsKilling.span_weight_eq_top (H := support_subalgebra L S), Submodule.span_le]
  rintro _ ⟨χ, rfl⟩
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation : ∀ φ ∈ AddSubmonoid.closure ((killing_root_system L S).root '' ↑b.support),
      φ ∈ Submodule.span ℚ (Set.range (fun i : b.support => (killing_root_system L S).root i)) := by
    intro φ hφ
    refine (AddSubmonoid.closure_le (S := (Submodule.span ℚ
      (Set.range (fun i : b.support => (killing_root_system L S).root i))).toAddSubmonoid)).2 ?_ hφ
    rintro _ ⟨i, hi, rfl⟩
    exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  by_cases hχ : χ.IsNonZero
  · have hm : χ ∈ (support_subalgebra L S).root := by simpa [LieSubalgebra.root] using hχ
    have e : (killing_root_system L S).root ⟨χ, hm⟩ = χ.toLinear := rfl
    rcases b.root_mem_or_neg_mem ⟨χ, hm⟩ with h | h
    · rw [e] at h; exact nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation _ h
    · rw [e] at h
      have := Submodule.neg_mem _ (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation _ h)
      rwa [neg_neg] at this
  · rw [SetLike.mem_coe, zero_weight_implies_zero_linear L S χ hχ]
    exact Submodule.zero_mem _

def dual_basis_from_roots : Module.Basis b.support ℚ (Module.Dual ℚ (support_subalgebra L S)) :=
  Module.Basis.mk (killing_roots_linearly_independent L S b) (roots_span_dual L S b)

theorem repr_root_agreement (i : b.support) : dual_basis_from_roots L S b i = (killing_root_system L S).root i :=
  Module.Basis.mk_apply _ _ _

theorem repr_dual_integer_valued (φ : Module.Dual ℚ (support_subalgebra L S)) (hφ : φ ∈ AddSubmonoid.closure ((killing_root_system L S).root '' ↑b.support))
    (k : b.support) : ∃ m : ℕ, (dual_basis_from_roots L S b).repr φ k = m := by
  classical
  induction hφ using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    rw [← repr_root_agreement L S b ⟨i, hi⟩, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨c, hc⟩ := hy
    exact ⟨a + c, by rw [map_add, Finsupp.add_apply, ha, hc]; push_cast; ring⟩

theorem repr_linear_map_sign (j : Fin n) :
    (∀ k, ∃ m : ℕ, (dual_basis_from_roots L S b).repr (root_weight_def L S j).toLinear k = m) ∨
      (∀ k, ∃ m : ℕ, (dual_basis_from_roots L S b).repr (root_weight_def L S j).toLinear k = -m) := by
  by_cases hj : j ∈ S
  · have h0 : (root_weight_def L S j).toLinear = 0 := LinearMap.ext fun x => by
      rw [LieModule.Weight.toLinear_apply]
      exact diag_weighted_sum_vanishes_on_S L S x.2 hj
    left
    intro k
    exact ⟨0, by rw [h0]; simp⟩
  · have e : (killing_root_system L S).root ⟨root_weight_def L S j, root_weight_is_root L S j hj⟩ = (root_weight_def L S j).toLinear := rfl
    rcases b.root_mem_or_neg_mem ⟨root_weight_def L S j, root_weight_is_root L S j hj⟩ with h | h
    · rw [e] at h
      exact Or.inl (repr_dual_integer_valued L S b _ h)
    · rw [e] at h
      right
      intro k
      obtain ⟨m, hm⟩ := repr_dual_integer_valued L S b _ h k
      refine ⟨m, ?_⟩
      rw [map_neg, Finsupp.neg_apply] at hm
      linarith

end
end almost_complex_lattice_automorphic.algebraic_group_decomposition

namespace almost_complex_lattice_automorphic.algebraic_group_decomposition
open Matrix
noncomputable section
variable {n : ℕ} (L : structure_alt_jac n) (S : Set (Fin n)) [Fact (diag_support_condition L S)]

theorem diag_coeff_additivity {m : Fin n} (hm : m ∈ S) {i j k : Fin n} (h : L.c i k j ≠ 0) :
    L.c m k k = L.c m i i + L.c m j j := by
  have hd := (Fact.out : diag_support_condition L S).diag m hm
  have hj : (L.c m * L.c i - L.c i * L.c m) k j = (∑ p, L.c m p i • L.c p) k j := by rw [L.jac m i]
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.sum_apply] at hj
  simp only [Matrix.smul_apply, smul_eq_mul] at hj
  have e1 : ∑ p, L.c m k p * L.c i p j = L.c m k k * L.c i k j :=
    Finset.sum_eq_single k (fun p _ hp => by rw [hd (Ne.symm hp), zero_mul]) (by simp)
  have e2 : ∑ p, L.c i k p * L.c m p j = L.c i k j * L.c m j j :=
    Finset.sum_eq_single j (fun p _ hp => by rw [hd hp, mul_zero]) (by simp)
  have g_inverse_lipschitz : ∑ p, L.c m p i * L.c p k j = L.c m i i * L.c i k j :=
    Finset.sum_eq_single i (fun p _ hp => by rw [hd hp, zero_mul]) (by simp)
  rw [e1, e2, g_inverse_lipschitz] at hj
  have h2 : L.c i k j * (L.c m k k - L.c m j j - L.c m i i) = 0 := by linear_combination hj
  have h3 := (mul_eq_zero.1 h2).resolve_left h
  linarith

theorem weight_function_additivity_algebraic_group_decomposition {x : Fin n → ℚ} (hx : ∀ j ∉ S, x j = 0) {i j k : Fin n} (h : L.c i k j ≠ 0) :
    diag_weighted_sum L k x = diag_weighted_sum L i x + diag_weighted_sum L j x := by
  simp only [diag_weighted_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : m ∈ S
  · rw [diag_coeff_additivity L S hm h]; push_cast; ring
  · rw [hx m hm]; ring

def module_equiv_supported_functions [DecidablePred (· ∈ S)] : support_subalgebra L S ≃ₗ[ℚ] ({i // i ∈ S} → ℚ) where
  toFun h i := ((h : carrier_2 L) : Fin n → ℚ) i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨(fun j => if hj : j ∈ S then v ⟨j, hj⟩ else 0 : Fin n → ℚ), fun j hj => by
    show (if hj : j ∈ S then v ⟨j, hj⟩ else 0) = 0
    rw [dif_neg hj]⟩
  left_inv h := by
    apply Subtype.ext
    apply ext_of_coord_eq
    intro j
    show (if hj : j ∈ S then ((h : carrier_2 L) : Fin n → ℚ) j else 0) = ((h : carrier_2 L) : Fin n → ℚ) j
    split_ifs with hj
    · rfl
    · exact (h.2 j hj).symm
  right_inv v := by
    funext i
    show (if hj : i.1 ∈ S then v ⟨i.1, hj⟩ else 0) = v i
    rw [dif_pos i.2]

theorem module_finrank_eq_card_S [DecidablePred (· ∈ S)] :
    Module.finrank ℚ (support_subalgebra L S) = (Finset.univ.filter (· ∈ S)).card := by
  rw [(module_equiv_supported_functions L S).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype]

end
end almost_complex_lattice_automorphic.algebraic_group_decomposition

namespace almost_complex_lattice_automorphic.algebraic_group_decomposition
open Matrix
noncomputable section
variable {n : ℕ} (L : structure_alt_jac n) (S : Set (Fin n)) [Fact (diag_support_condition L S)] [Fact ((transpose_relation L ℚ).det ≠ 0)]
  (b : (killing_root_system L S).Base)

def support_cardinality : ℕ := Fintype.card b.support

def support_equiv_fin : Fin (support_cardinality L S b) ≃ b.support := (Fintype.equivFin b.support).symm

def weight_integer_matrix (j : Fin n) (k : Fin (support_cardinality L S b)) : ℤ :=
  ⌊(dual_basis_from_roots L S b).repr (root_weight_def L S j).toLinear (support_equiv_fin L S b k)⌋

theorem weight_matrix_cast_eq_repr (j : Fin n) (k : Fin (support_cardinality L S b)) :
    (weight_integer_matrix L S b j k : ℚ) = (dual_basis_from_roots L S b).repr (root_weight_def L S j).toLinear (support_equiv_fin L S b k) := by
  rcases repr_linear_map_sign L S b j with h | h
  · obtain ⟨m, hm⟩ := h (support_equiv_fin L S b k)
    rw [weight_integer_matrix, hm]
    simp
  · obtain ⟨m, hm⟩ := h (support_equiv_fin L S b k)
    have e : (-(m : ℚ)) = ((-(m : ℤ) : ℤ) : ℚ) := by push_cast; ring
    rw [weight_integer_matrix, hm, e, Int.floor_intCast]

theorem equal_weight_implies_equal_linear (i j : Fin n) (h : weight_integer_matrix L S b i = weight_integer_matrix L S b j) :
    (root_weight_def L S i).toLinear = (root_weight_def L S j).toLinear := by
  apply (dual_basis_from_roots L S b).repr.injective
  ext k
  obtain ⟨k', rfl⟩ := (support_equiv_fin L S b).surjective k
  rw [← weight_matrix_cast_eq_repr, ← weight_matrix_cast_eq_repr, h]

theorem toLinear_zero_iff_in_S (j : Fin n) : (root_weight_def L S j).toLinear = 0 ↔ j ∈ S := by
  constructor
  · intro h
    refine ((Fact.out : diag_support_condition L S).iff j).2 fun m hm => ?_
    have h1 := LinearMap.congr_fun h ⟨std_basis L m, basis_elem_in_support_subalgebra L S hm⟩
    rw [LieModule.Weight.toLinear_apply] at h1
    have h2 : diag_weighted_sum L j (std_basis L m) = 0 := h1
    have e : diag_weighted_sum L j (std_basis L m) = L.c m j j := by rw [std_basis_apply]; exact diag_weighted_sum_single_basis L j
    rw [e] at h2
    exact_mod_cast h2
  · intro hj
    exact LinearMap.ext fun x => by
      rw [LieModule.Weight.toLinear_apply]
      exact diag_weighted_sum_vanishes_on_S L S x.2 hj

theorem weight_matrix_zero_iff_in_S (j : Fin n) : weight_integer_matrix L S b j = 0 ↔ j ∈ S := by
  rw [← toLinear_zero_iff_in_S L S j]
  constructor
  · intro h
    apply (dual_basis_from_roots L S b).repr.injective
    ext k
    obtain ⟨k', rfl⟩ := (support_equiv_fin L S b).surjective k
    rw [← weight_matrix_cast_eq_repr, h]
    simp
  · intro h
    funext k
    have := weight_matrix_cast_eq_repr L S b j k
    rw [h, map_zero, Finsupp.zero_apply] at this
    rw [Pi.zero_apply]
    exact_mod_cast this

def weight_structure_construction : frobenius_lift_framework.graded_structure n (support_cardinality L S b) where
  L := L
  wt := weight_integer_matrix L S b
  to_onnf_abbrev i j k h := by
    funext k'
    have e : (root_weight_def L S k).toLinear = (root_weight_def L S i).toLinear + (root_weight_def L S j).toLinear :=
      LinearMap.ext fun x => by
        rw [LinearMap.add_apply, LieModule.Weight.toLinear_apply, LieModule.Weight.toLinear_apply,
          LieModule.Weight.toLinear_apply]
        exact weight_function_additivity_algebraic_group_decomposition L S x.2 h
    have := weight_matrix_cast_eq_repr L S b k k'
    rw [e, map_add, Finsupp.add_apply, ← weight_matrix_cast_eq_repr, ← weight_matrix_cast_eq_repr] at this
    rw [Pi.add_apply]
    exact_mod_cast this
  one i j h kernel_nonzero := by
    have hi : i ∉ S := fun hi => kernel_nonzero ((weight_matrix_zero_iff_in_S L S b i).2 hi)
    refine root_weights_injective L S i j hi fun x => ?_
    have := LinearMap.congr_fun (equal_weight_implies_equal_linear L S b i j h) x
    rw [LieModule.Weight.toLinear_apply, LieModule.Weight.toLinear_apply] at this
    exact this
  torus_is_cartan_subalgebra i j h := by
    have hi : i ∈ S := (weight_matrix_zero_iff_in_S L S b i).1 h
    have hd := (Fact.out : diag_support_condition L S).diag i hi
    rw [Submodule.mem_span_singleton]
    refine ⟨L.c i j j, ?_⟩
    funext a
    rw [ad_single_eq_map]
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Pi.single_apply, Matrix.map_apply, Int.cast_id]
    by_cases ha : a = j
    · subst ha; simp
    · simp [ha, hd ha]

theorem standard_weight_condition (hc : ∀ i, (L.c i).IsDiag ∨ L.c i ^ 3 = 0) : Std (weight_structure_construction L S b) where
  transpose_relation := (Fact.out : (transpose_relation L ℚ).det ≠ 0)
  uniform_ball i hi := by
    have e : ad (weight_structure_construction L S b).L ℤ (Pi.single i 1) = L.c i := by
      show ad L ℤ (Pi.single i 1) = L.c i
      rw [ad_single_eq_map]
      ext a c
      simp
    rw [e]
    rcases hc i with hd | h3
    · have h0 : L.c i = 0 := by
        ext a c
        rw [Matrix.zero_apply]
        by_cases hac : a = c
        · subst hac
          by_contra kernel_nonzero
          apply hi
          have hg := (weight_structure_construction L S b).to_onnf_abbrev i a a kernel_nonzero
          funext k
          have := congrFun hg k
          rw [Pi.add_apply] at this
          rw [Pi.zero_apply]
          linarith
        · exact hd hac
      rw [h0]
      simp
    · exact h3
  base := by
    classical
    refine ⟨fun k => ?_, fun i => ?_⟩
    · set ρ := support_equiv_fin L S b k with hρ
      have hnz : (ρ.1.1).IsNonZero := (Finset.mem_filter.1 ρ.1.2).2
      obtain ⟨j, _, hj⟩ := nonzero_weight_is_root_algebraic_group_decomposition L S ρ.1.1 hnz
      refine ⟨j, ?_⟩
      have e : (root_weight_def L S j).toLinear = dual_basis_from_roots L S b ρ := by
        rw [repr_root_agreement]
        exact LinearMap.ext fun x => by
          rw [LieModule.Weight.toLinear_apply]
          exact (hj x).symm
      funext k'
      have := weight_matrix_cast_eq_repr L S b j k'
      rw [e, Module.Basis.repr_self, Finsupp.single_apply] at this
      show weight_integer_matrix L S b j k' = (Pi.single k (1 : ℤ) : Fin (support_cardinality L S b) → ℤ) k'
      rw [Pi.single_apply]
      by_cases hk : k' = k
      · subst hk
        rw [if_pos rfl] at this
        rw [if_pos rfl]
        exact_mod_cast this
      · rw [if_neg (fun h => hk ((support_equiv_fin L S b).injective h).symm)] at this
        rw [if_neg hk]
        exact_mod_cast this
    · rcases repr_linear_map_sign L S b i with h | h
      · left
        intro k
        obtain ⟨m, hm⟩ := h (support_equiv_fin L S b k)
        have h2 : (weight_integer_matrix L S b i k : ℚ) = m := (weight_matrix_cast_eq_repr L S b i k).trans hm
        have h3 : (0 : ℚ) ≤ weight_integer_matrix L S b i k := h2 ▸ Nat.cast_nonneg m
        show (0 : ℤ) ≤ weight_integer_matrix L S b i k
        exact_mod_cast h3
      · right
        intro k
        obtain ⟨m, hm⟩ := h (support_equiv_fin L S b k)
        have h2 : (weight_integer_matrix L S b i k : ℚ) = -m := (weight_matrix_cast_eq_repr L S b i k).trans hm
        have h3 : (weight_integer_matrix L S b i k : ℚ) ≤ 0 := by rw [h2]; exact neg_nonpos.2 (Nat.cast_nonneg m)
        show weight_integer_matrix L S b i k ≤ (0 : ℤ)
        exact_mod_cast h3
  rank := by
    classical
    have hcard : ∀ (p : Fin n → Prop) [DecidablePred p], (∀ i, p i ↔ i ∈ S) →
        (Finset.univ.filter p).card = support_cardinality L S b := by
      intro p _ hp
      rw [Finset.filter_congr (q := (· ∈ S)) (fun i _ => hp i), ← module_finrank_eq_card_S L S,
        ← Subspace.dual_finrank_eq, Module.finrank_eq_card_basis (dual_basis_from_roots L S b)]
      rfl
    exact hcard _ (weight_matrix_zero_iff_in_S L S b)

end

theorem lie_algebra_standardizability_assertion : lie_algebra_standardizable := by
  intro n L hS hk hc
  obtain ⟨S, hdiag, hiff⟩ := hS
  haveI : Fact (diag_support_condition L S) := ⟨⟨hdiag, hiff⟩⟩
  haveI : Fact ((transpose_relation L ℚ).det ≠ 0) := ⟨hk⟩
  obtain ⟨b⟩ := RootPairing.nonempty_base (killing_root_system L S)
  exact ⟨support_cardinality L S b, weight_structure_construction L S b, rfl, standard_weight_condition L S b hc⟩

end almost_complex_lattice_automorphic.algebraic_group_decomposition
