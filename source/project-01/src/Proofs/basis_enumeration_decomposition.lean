module
public import Proofs.specialization_height_bound_2
public import Proofs.homogenize_polynomial

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.affine_cover_data_matrix_quadratic_forms.basis_enumeration_generator_decomposition
open MvPolynomial Module diophantine_approximation_height_bounds

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

variable (K) in
def basis_enum : ℕ → K
  | 0 => 1
  | k + 1 => if h : k < finrank ℚ K then finBasis ℚ K ⟨k, h⟩ else 1

theorem basis_enum_nonzero (k : ℕ) : basis_enum K k ≠ 0 := by
  cases k with
  | zero => exact one_ne_zero
  | succ k =>
    simp only [basis_enum]
    split_ifs
    · exact (finBasis ℚ K).ne_zero _
    · exact one_ne_zero

variable (K n) in
def top : ℕ := finrank ℚ K * (n + 2) + (n + 1)

def mod_index (n b : ℕ) : Fin (n + 2) := ⟨b % (n + 2), Nat.mod_lt _ (by omega)⟩

theorem mod_index_recovers_j (j : Fin (n + 2)) (k : ℕ) : mod_index n (k * (n + 2) + j) = j :=
  Fin.ext (show (k * (n + 2) + (j : ℕ)) % (n + 2) = j by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt])

theorem div_mul_add_eq (j : Fin (n + 2)) (k : ℕ) : (k * (n + 2) + j) / (n + 2) = k := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt j.isLt, Nat.zero_add]

theorem mul_add_lt_bound {k : ℕ} (hk : k ≤ finrank ℚ K) (j : Fin (n + 2)) : k * (n + 2) + j < top K n + 1 :=
  calc k * (n + 2) + j < k * (n + 2) + (n + 2) := Nat.add_lt_add_left j.isLt _
    _ ≤ finrank ℚ K * (n + 2) + (n + 2) := Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) _
    _ = top K n + 1 := by unfold top; ring

section Field

variable (F : MvPolynomial (Fin (n + 2)) K) [(Ideal.span {F}).IsPrime]

def gen (b : ℕ) : hypersurface_fraction_ring F := iterated_C_ring_hom F (basis_enum K (b / (n + 2))) * regular_add_scalar F (mod_index n b)

theorem gen_decompose (j : Fin (n + 2)) (k : ℕ) : gen F (k * (n + 2) + j) = iterated_C_ring_hom F (basis_enum K k) * regular_add_scalar F j := by
  rw [gen, div_mul_add_eq, mod_index_recovers_j]

def subfield_gen : Subfield (hypersurface_fraction_ring F) := Subfield.closure (Set.range fun b : Fin (top K n + 1) => gen F b)

instance : CharZero (subfield_gen F) := (subfield_gen F).subtype.charZero

theorem gen_mem_span {k : ℕ} (hk : k ≤ finrank ℚ K) (j : Fin (n + 2)) : iterated_C_ring_hom F (basis_enum K k) * regular_add_scalar F j ∈ subfield_gen F := by
  rw [← gen_decompose]
  exact Subfield.subset_closure ⟨⟨_, mul_add_lt_bound hk j⟩, rfl⟩

theorem root_mem (i : Fin (n + 2)) : regular_add_scalar F i ∈ subfield_gen F := by
  simpa [basis_enum] using gen_mem_span F (Nat.zero_le _) i

theorem embedding_mem (hc : ∀ i, mk_word F i ≠ 0) (c : K) : iterated_C_ring_hom F c ∈ subfield_gen F := by
  have hb : ∀ k : Fin (finrank ℚ K), iterated_C_ring_hom F (finBasis ℚ K k) ∈ subfield_gen F := fun k => by
    have h := gen_mem_span F (Nat.succ_le_of_lt k.isLt) 0
    simpa [basis_enum, k.isLt, regular_add_scalar, div_self (hc 0)] using h
  rw [← (finBasis ℚ K).sum_repr c, map_sum]
  refine sum_mem fun k _ => ?_
  rw [Rat.smul_def, map_mul, map_ratCast]
  exact mul_mem (SubfieldClass.ratCast_mem _ _) (hb k)

def root_in_subfield (i : Fin (n + 2)) : subfield_gen F := ⟨regular_add_scalar F i, root_mem F i⟩

def embedding_ring_hom (hc : ∀ i, mk_word F i ≠ 0) : K →+* subfield_gen F := (iterated_C_ring_hom F).codRestrict (subfield_gen F) (embedding_mem F hc)

def gen_in_subfield (b : Fin (top K n + 1)) : subfield_gen F := ⟨gen F b, Subfield.subset_closure ⟨b, rfl⟩⟩

variable (hc : ∀ i, mk_word F i ≠ 0)
include hc

theorem gen_in_subfield_eq (b : Fin (top K n + 1)) : gen_in_subfield F b = embedding_ring_hom F hc (basis_enum K (b / (n + 2))) * root_in_subfield F (mod_index n b) := rfl

theorem generator_decomposition_in_subfield {k : ℕ} (hk : k ≤ finrank ℚ K) (j : Fin (n + 2)) :
    gen_in_subfield F ⟨k * (n + 2) + j, mul_add_lt_bound hk j⟩ = embedding_ring_hom F hc (basis_enum K k) * root_in_subfield F j :=
  Subtype.ext (gen_decompose F j k)

theorem root_zero_equals_one : root_in_subfield F 0 = 1 := Subtype.ext (div_self (hc 0))

theorem root_nonzero_basis_enumeration_generator_decomposition (i : Fin (n + 2)) : root_in_subfield F i ≠ 0 := fun h =>
  div_ne_zero (hc i) (hc 0) (congrArg Subtype.val h)

theorem at_zero_eq_one_basis_enumeration_generator_decomposition : gen_in_subfield F 0 = 1 := by
  have h := generator_decomposition_in_subfield F hc (Nat.zero_le (finrank ℚ K)) 0
  simp only [zero_mul, Fin.val_zero, add_zero, root_zero_equals_one F hc, mul_one] at h
  rw [show (0 : Fin (top K n + 1)) = ⟨0, _⟩ from rfl, h]
  simp [basis_enum]

theorem nonzero_basis_enumeration_generator_decomposition (b : Fin (top K n + 1)) : gen_in_subfield F b ≠ 0 := by
  rw [gen_in_subfield_eq F hc]
  exact mul_ne_zero ((map_ne_zero _).2 (basis_enum_nonzero _)) (root_nonzero_basis_enumeration_generator_decomposition F hc _)

omit hc in
theorem range_generates_subfield : Subfield.closure (Set.range (gen_in_subfield F)) = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  have hy : (y : hypersurface_fraction_ring F) ∈ (Subfield.closure (Set.range (gen_in_subfield F))).map (subfield_gen F).subtype := by
    rw [RingHom.map_field_closure, ← Set.range_comp]
    exact y.2
  obtain ⟨y', hy', h⟩ := Subfield.mem_map.1 hy
  rwa [show y' = y from Subtype.ext h] at hy'

theorem ratio_in_adjoin (b : Fin (top K n + 1)) (c : K) :
    embedding_ring_hom F hc c ∈ Algebra.adjoin ℚ (Set.range fun i => gen_in_subfield F i / gen_in_subfield F b) := by
  have hγ : basis_enum K (b / (n + 2)) ≠ 0 := basis_enum_nonzero _
  have hmem : ∀ k : Fin (finrank ℚ K), embedding_ring_hom F hc (finBasis ℚ K k) / embedding_ring_hom F hc (basis_enum K (b / (n + 2))) ∈
      Algebra.adjoin ℚ (Set.range fun i => gen_in_subfield F i / gen_in_subfield F b) := fun k => by
    refine Algebra.subset_adjoin ⟨⟨_, mul_add_lt_bound (k := (k : ℕ) + 1) (Nat.succ_le_of_lt k.isLt) (mod_index n b)⟩, ?_⟩
    simp only
    rw [generator_decomposition_in_subfield F hc (Nat.succ_le_of_lt k.isLt), gen_in_subfield_eq F hc b, mul_div_mul_right _ _ (root_nonzero_basis_enumeration_generator_decomposition F hc _)]
    simp [basis_enum, k.isLt]
  have key : embedding_ring_hom F hc c = ∑ k, (finBasis ℚ K).repr (c * basis_enum K (b / (n + 2))) k •
      (embedding_ring_hom F hc (finBasis ℚ K k) / embedding_ring_hom F hc (basis_enum K (b / (n + 2)))) := by
    rw [show ∑ k, (finBasis ℚ K).repr (c * basis_enum K (b / (n + 2))) k •
        (embedding_ring_hom F hc (finBasis ℚ K k) / embedding_ring_hom F hc (basis_enum K (b / (n + 2)))) =
        embedding_ring_hom F hc (∑ k, (finBasis ℚ K).repr (c * basis_enum K (b / (n + 2))) k • finBasis ℚ K k) /
          embedding_ring_hom F hc (basis_enum K (b / (n + 2))) by
      rw [map_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by rw [map_rat_smul, smul_div_assoc],
      (finBasis ℚ K).sum_repr, map_mul, mul_div_assoc, div_self ((map_ne_zero _).2 hγ), mul_one]
  rw [key]
  exact Subalgebra.sum_mem _ fun k _ => Subalgebra.smul_mem _ (hmem k) _

theorem eval2_compatibility (p : MvPolynomial (Fin (n + 2)) K) :
    ((eval₂ (embedding_ring_hom F hc) (root_in_subfield F) p : subfield_gen F) : hypersurface_fraction_ring F) = eval₂ (iterated_C_ring_hom F) (regular_add_scalar F) p := by
  rw [show ((eval₂ (embedding_ring_hom F hc) (root_in_subfield F) p : subfield_gen F) : hypersurface_fraction_ring F) = (subfield_gen F).subtype (eval₂ (embedding_ring_hom F hc) (root_in_subfield F) p) from rfl,
    eval₂_comp_left]
  congr 1

theorem homogeneous_eval2_vanishes_iff_dvd {d : ℕ} {p : MvPolynomial (Fin (n + 2)) K} (hp : p.IsHomogeneous d) :
    eval₂ (embedding_ring_hom F hc) (root_in_subfield F) p = 0 ↔ F ∣ p := by
  rw [← eval_normalized_var_zero_iff_div F (hc 0) hp, ← eval2_compatibility F hc, ZeroMemClass.coe_eq_zero]

theorem eval2_hom_injective (hl : pderiv (Fin.last _) F ≠ 0) :
    Function.Injective (eval₂Hom (embedding_ring_hom F hc) (root_in_subfield F ∘ mid)) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have h1 : eval₂ (embedding_ring_hom F hc) (root_in_subfield F) (scaled_polynomial p) = 0 := by
    rw [eval2_homogenize _ _ (root_zero_equals_one F hc)]
    exact hp
  have h2 := pderiv_dvd_forces_zero hl (homogenize_vars_avoid_last p)
    ((homogeneous_eval2_vanishes_iff_dvd F hc (homogenize_is_homogeneous_basis_enumeration_generator_decomposition p)).1 h1)
  rw [← homogenize_two_vars_eval p, h2, map_zero]

theorem homogeneous_F_annihilates_aeval {N : ℕ} (hF : F.IsHomogeneous N) :
    Polynomial.eval₂ (eval₂Hom (embedding_ring_hom F hc) (root_in_subfield F ∘ mid)) (root_in_subfield F (Fin.last _)) (aeval (polynomial_lift_vars K n) F) = 0 := by
  rw [polynomial_eval2_lift]
  have h1 : (eval₂Hom (embedding_ring_hom F hc) (root_in_subfield F ∘ mid)).comp C = embedding_ring_hom F hc := RingHom.ext fun c => by simp
  have h2 : (Fin.cons 1 (Fin.snoc (fun j => eval₂Hom (embedding_ring_hom F hc) (root_in_subfield F ∘ mid) (X j)) (root_in_subfield F (Fin.last _))) :
      Fin (n + 2) → subfield_gen F) = root_in_subfield F := by
    conv_rhs => rw [← fin_cons_snoc_inverse (root_in_subfield F)]
    simp [root_zero_equals_one F hc, mid]
  rw [h1, h2]
  exact (homogeneous_eval2_vanishes_iff_dvd F hc hF).2 dvd_rfl

end Field

theorem subfield_closure_implies_adjoin_top {E : Type} [Field E] {_ : Algebra ℚ E} {s : Set E}
    (h : Subfield.closure s = ⊤) : IntermediateField.adjoin ℚ s = ⊤ :=
  eq_top_iff.2 fun y _ => (Subfield.closure_le (t := (IntermediateField.adjoin ℚ s).toSubfield)).2
    (IntermediateField.subset_adjoin ℚ s) (h ▸ Subfield.mem_top y)

section auxiliary_system_monotonicity

variable (F : MvPolynomial (Fin (n + 2)) K) [(Ideal.span {F}).IsPrime]

def target_field : Type := subfield_gen F

instance : Field (target_field F) := inferInstanceAs (Field (subfield_gen F))

instance : CharZero (target_field F) := inferInstanceAs (CharZero (subfield_gen F))

def generator_map_basis_enumeration_generator_decomposition (i : Fin (n + 2)) : target_field F := root_in_subfield F i

def normalized_sequence (b : Fin (top K n + 1)) : target_field F := gen_in_subfield F b

def ring_hom_from_K (hc : ∀ i, mk_word F i ≠ 0) : K →+* target_field F := embedding_ring_hom F hc

theorem range_normalized_generates_subfield : Subfield.closure (Set.range (normalized_sequence F)) = ⊤ := range_generates_subfield F

theorem smul_sum_pointwise {ι : Type} [Fintype ι] (g : ι → target_field F) (D : ι → Derivation ℚ (target_field F) (target_field F))
    (y : target_field F) : (∑ j, g j • D j) y = ∑ j, g j * D j y := by
  rw [← Derivation.coeFnAddMonoidHom_apply (∑ j, g j • D j), map_sum, Finset.sum_apply]
  simp only [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, smul_eq_mul]

variable (hc : ∀ i, mk_word F i ≠ 0)
include hc

theorem z_at_zero_eq_one : generator_map_basis_enumeration_generator_decomposition F 0 = 1 := root_zero_equals_one F hc

theorem x_factorization (b : Fin (top K n + 1)) : normalized_sequence F b = ring_hom_from_K F hc (basis_enum K (b / (n + 2))) * generator_map_basis_enumeration_generator_decomposition F (mod_index n b) := rfl

theorem derivation_annihilates_gamma (d : Derivation ℚ (target_field F) (target_field F)) (c : K) : d (ring_hom_from_K F hc c) = 0 := by
  have hy : IsIntegral ℚ (ring_hom_from_K F hc c) := (Algebra.IsIntegral.isIntegral c).map (ring_hom_from_K F hc).toRatAlgHom
  have hsep : (minpoly ℚ (ring_hom_from_K F hc c)).Separable := (minpoly.irreducible hy).separable
  have h0 := d.map_aeval (minpoly ℚ (ring_hom_from_K F hc c)) (ring_hom_from_K F hc c)
  rw [minpoly.aeval, map_zero] at h0
  exact (smul_eq_zero.mp h0.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval ℚ _))

theorem exists_dual_basis_derivations_basis_enumeration_generator_decomposition {N : ℕ} (hF : F.IsHomogeneous N) (hF0 : F ≠ 0) (hl : pderiv (Fin.last _) F ≠ 0) :
    ∃ shift_deriv : Basis (Fin n) (target_field F) (Derivation ℚ (target_field F) (target_field F)),
      ∀ i j : Fin n, shift_deriv j (generator_map_basis_enumeration_generator_decomposition F (mid i)) = if i = j then 1 else 0 := by
  letI : Algebra K (target_field F) := (ring_hom_from_K F hc).toAlgebra
  letI : Algebra (MvPolynomial (Fin n) K) (target_field F) := (eval₂Hom (ring_hom_from_K F hc) (generator_map_basis_enumeration_generator_decomposition F ∘ mid)).toAlgebra
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : ∀ p, algebraMap (MvPolynomial (Fin n) K) (target_field F) p = eval₂ (ring_hom_from_K F hc) (generator_map_basis_enumeration_generator_decomposition F ∘ mid) p :=
    fun _ => rfl
  haveI : IsScalarTower K (MvPolynomial (Fin n) K) (target_field F) := IsScalarTower.of_algebraMap_eq fun c => by
    rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, MvPolynomial.algebraMap_eq, eval₂_C]
    rfl
  haveI : IsScalarTower ℚ K (target_field F) := IsScalarTower.of_algebraMap_eq fun q => by
    rw [eq_ratCast (algebraMap ℚ (target_field F)), eq_ratCast (algebraMap ℚ K), RingHom.algebraMap_toAlgebra,
      map_ratCast]
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) K) (target_field F)) := eval2_hom_injective F hc hl
  haveI : FaithfulSMul (MvPolynomial (Fin n) K) (target_field F) := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  letI : Algebra (FractionRing (MvPolynomial (Fin n) K)) (target_field F) := FractionRing.liftAlgebra _ _
  haveI : IsScalarTower (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) (target_field F) :=
    FractionRing.isScalarTower_liftAlgebra _ _
  haveI : CharZero (FractionRing (MvPolynomial (Fin n) K)) :=
    (algebraMap (FractionRing (MvPolynomial (Fin n) K)) (target_field F)).charZero
  have hQ : ∀ p, algebraMap (FractionRing (MvPolynomial (Fin n) K)) (target_field F)
      (algebraMap _ (FractionRing (MvPolynomial (Fin n) K)) p) = eval₂ (ring_hom_from_K F hc) (generator_map_basis_enumeration_generator_decomposition F ∘ mid) p := fun p =>
    (IsScalarTower.algebraMap_apply _ (FractionRing (MvPolynomial (Fin n) K)) (target_field F) p).symm
  have hι : ∀ c, IsIntegral (FractionRing (MvPolynomial (Fin n) K)) (ring_hom_from_K F hc c) := fun c => by
    rw [show ring_hom_from_K F hc c = algebraMap (FractionRing (MvPolynomial (Fin n) K)) (target_field F)
      (algebraMap _ (FractionRing (MvPolynomial (Fin n) K)) (C c)) by rw [hQ, eval₂_C]]
    exact isIntegral_algebraMap
  have hz : ∀ i, IsIntegral (FractionRing (MvPolynomial (Fin n) K)) (generator_map_basis_enumeration_generator_decomposition F i) := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [z_at_zero_eq_one F hc]
      exact isIntegral_one
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.succ_last]
        have halg : IsAlgebraic (MvPolynomial (Fin n) K) (generator_map_basis_enumeration_generator_decomposition F (Fin.last _)) :=
          ⟨_, aeval_homogeneous_nonzero hF hF0, by rw [Polynomial.aeval_def]; exact homogeneous_F_annihilates_aeval F hc hF⟩
        exact (halg.extendScalars (IsFractionRing.injective _ _)).isIntegral
      · rw [Fin.succ_castSucc, show generator_map_basis_enumeration_generator_decomposition F j.succ.castSucc = algebraMap (FractionRing (MvPolynomial (Fin n) K))
          (target_field F) (algebraMap _ (FractionRing (MvPolynomial (Fin n) K)) (X j)) by rw [hQ, eval₂_X]; rfl]
        exact isIntegral_algebraMap
  haveI : Algebra.IsAlgebraic (FractionRing (MvPolynomial (Fin n) K)) (target_field F) := ⟨fun y => by
    have hS : ∀ x ∈ Set.range (normalized_sequence F), IsIntegral (FractionRing (MvPolynomial (Fin n) K)) x := by
      rintro _ ⟨b, rfl⟩
      rw [x_factorization F hc]
      exact (hι _).mul (hz _)
    have hy : y ∈ IntermediateField.adjoin (FractionRing (MvPolynomial (Fin n) K)) (Set.range (normalized_sequence F)) :=
      (Subfield.closure_le (t := (IntermediateField.adjoin (FractionRing (MvPolynomial (Fin n) K))
        (Set.range (normalized_sequence F))).toSubfield)).2 (IntermediateField.subset_adjoin _ _)
        (range_normalized_generates_subfield F ▸ Subfield.mem_top y)
    exact ((IntermediateField.isAlgebraic_adjoin hS).isAlgebraic ⟨y, hy⟩).algHom (IntermediateField.val _)⟩
  haveI : Algebra.FormallyEtale (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors _)
  haveI : Algebra.FormallyEtale (FractionRing (MvPolynomial (Fin n) K)) (target_field F) :=
    Algebra.FormallyEtale.of_isSeparable _ _
  haveI : Algebra.FormallyEtale (MvPolynomial (Fin n) K) (target_field F) :=
    Algebra.FormallyEtale.comp (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) (target_field F)
  have hb := KaehlerDifferential.isBaseChange_of_formallyEtale K (MvPolynomial (Fin n) K) (target_field F)
  let b := hb.basis (KaehlerDifferential.mvPolynomialBasis K (Fin n))
  have h_ball_bound_3 : ∀ j, b j = KaehlerDifferential.D K (target_field F) (generator_map_basis_enumeration_generator_decomposition F (mid j)) := fun j => by
    rw [IsBaseChange.basis_apply, KaehlerDifferential.mvPolynomialBasis_apply, KaehlerDifferential.map_D, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions,
      eval₂_X]
    rfl
  let D : Fin n → Derivation ℚ (target_field F) (target_field F) := fun i =>
    Derivation.restrictScalars ℚ ((b.coord i).compDer (KaehlerDifferential.D K (target_field F)))
  have hD : ∀ i j, D j (generator_map_basis_enumeration_generator_decomposition F (mid i)) = if i = j then 1 else 0 := fun i j => by
    change b.coord j (KaehlerDifferential.D K (target_field F) (generator_map_basis_enumeration_generator_decomposition F (mid i))) = _
    rw [← h_ball_bound_3, b.coord_apply, b.repr_self, Finsupp.single_apply]
  have hli : LinearIndependent (target_field F) D := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrArg (fun d : Derivation ℚ (target_field F) (target_field F) => d (generator_map_basis_enumeration_generator_decomposition F (mid i))) hg
    simpa [smul_sum_pointwise, hD] using h
  have homogeneous_submodule_as_span : ⊤ ≤ Submodule.span (target_field F) (Set.range D) := by
    intro d _
    have hd' : ∀ i, (d - ∑ j, d (generator_map_basis_enumeration_generator_decomposition F (mid j)) • D j) (generator_map_basis_enumeration_generator_decomposition F (mid i)) = 0 := fun i => by
      simp [smul_sum_pointwise, hD]
    let d' : Derivation ℚ (target_field F) (target_field F) := d - ∑ j, d (generator_map_basis_enumeration_generator_decomposition F (mid j)) • D j
    let iterated_shift_composition : Derivation K (target_field F) (target_field F) := Derivation.mk'
      { toFun := d'
        map_add' := fun a a' => map_add d' a a'
        map_smul' := fun c y => by
          change d' (algebraMap K (target_field F) c * y) = algebraMap K (target_field F) c * d' y
          rw [Derivation.leibniz, RingHom.algebraMap_toAlgebra, derivation_annihilates_gamma F hc, smul_zero, add_zero,
            smul_eq_mul] }
      (fun a a' => d'.leibniz a a')
    have hK : iterated_shift_composition.liftKaehlerDifferential = 0 := b.ext fun j => by
      rw [h_ball_bound_3, Derivation.liftKaehlerDifferential_comp_D, LinearMap.zero_apply]
      exact hd' j
    have h0 : d - ∑ j, d (generator_map_basis_enumeration_generator_decomposition F (mid j)) • D j = 0 := Derivation.ext fun y => by
      have h := LinearMap.congr_fun hK (KaehlerDifferential.D K (target_field F) y)
      rw [Derivation.liftKaehlerDifferential_comp_D, LinearMap.zero_apply] at h
      exact h
    rw [sub_eq_zero.1 h0]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  exact ⟨Basis.mk hli homogeneous_submodule_as_span, fun i j => by rw [Basis.mk_apply]; exact hD i j⟩

def computable_pair_computable_function_closure_5_2 (shift_deriv : Basis (Fin n) (target_field F) (Derivation ℚ (target_field F) (target_field F))) : Pair where
  K := target_field F
  M := top K n
  x := normalized_sequence F
  x_zero := at_zero_eq_one_basis_enumeration_generator_decomposition F hc
  x_ne := nonzero_basis_enumeration_generator_decomposition F hc
  adjoin_eq_top_2 := subfield_closure_implies_adjoin_top (range_normalized_generates_subfield F)
  n := n
  shift_deriv := shift_deriv
  r := 1
  g := fun _ => 1
  deg := fun _ => 0
  homogeneous := fun _ => isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

def make_instance (shift_deriv : Basis (Fin n) (target_field F) (Derivation ℚ (target_field F) (target_field F)))
    (fderiv_of_smooth_map_differentiable : ∀ i j : Fin n, shift_deriv j (generator_map_basis_enumeration_generator_decomposition F (mid i)) = if i = j then 1 else 0) : cone_data_transcendence_cone_existence (computable_pair_computable_function_closure_5_2 F hc shift_deriv) F where
  ι := ring_hom_from_K F hc
  z := generator_map_basis_enumeration_generator_decomposition F
  z_zero := z_at_zero_eq_one F hc
  e := fun b => mod_index n b
  γ := fun b => basis_enum K (b / (n + 2))
  e_zero_eq_one_antisymmetric_bilinear_lattice := Fin.ext (by simp [mod_index])
  x_inl_formula := x_factorization F hc
  mvpoly_eq_sum_monomials_from_support := fun i => ⟨⟨i, (by simpa using mul_add_lt_bound (K := K) (n := n) (Nat.zero_le _) i : (i : ℕ) < top K n + 1)⟩,
    Fin.ext (Nat.mod_eq_of_lt i.isLt)⟩
  k_in_integral_closure_range := fun b c => ratio_in_adjoin F hc b c
  empty := fun _ => rfl
  build_monic_poly := fun _ _ hp => homogeneous_eval2_vanishes_iff_dvd F hc hp
  dual := fderiv_of_smooth_map_differentiable

end auxiliary_system_monotonicity

end bounded_height_framework_2.V.affine_cover_data_matrix_quadratic_forms.basis_enumeration_generator_decomposition

namespace bounded_height_framework_2.V.affine_cover_data_matrix_quadratic_forms
open basis_enumeration_generator_decomposition MvPolynomial

theorem model_condition_main : model_condition := by
  intro K _ _ n N F hN hF hP hl
  haveI : (Ideal.span {F}).IsPrime := (Ideal.span_singleton_prime hP.ne_zero).2 hP
  have hc : ∀ i, mk_word F i ≠ 0 := variable_nonzero_in_fraction_ring_basis_enumeration_generator_decomposition F hN hF hP.ne_zero
  obtain ⟨shift_deriv, fderiv_of_smooth_map_differentiable⟩ := exists_dual_basis_derivations_basis_enumeration_generator_decomposition F hc hF hP.ne_zero hl
  refine ⟨computable_pair_computable_function_closure_5_2 F hc shift_deriv, rfl, ?_⟩
  have hcast : ∀ h : n + 2 = n + 2, rename (Fin.cast h) F = F := fun h => by
    rw [show (Fin.cast h : Fin (n + 2) → Fin (n + 2)) = id from funext fun i => Fin.ext rfl, rename_id]
    rfl
  show Nonempty (cone_data_transcendence_cone_existence (computable_pair_computable_function_closure_5_2 F hc shift_deriv) (rename (Fin.cast (rfl : n + 2 = n + 2)) F))
  rw [hcast]
  exact ⟨make_instance F hc shift_deriv fderiv_of_smooth_map_differentiable⟩

end bounded_height_framework_2.V.affine_cover_data_matrix_quadratic_forms
