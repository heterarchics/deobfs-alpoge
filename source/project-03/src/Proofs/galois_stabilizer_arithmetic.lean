import Mathlib

namespace galois_stabilizer_spec

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Height
open scoped Polynomial nonZeroDivisors ComplexConjugate

section Galois
variable {Ω : Type} [Field Ω]

def stabilizer_of_fixed_point (S : Set Ω) : Subgroup (RingAut Ω) where
  carrier := {g | ∀ z ∈ S, g z = z}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb z hz := by
    show a (b z) = z
    rw [hb z hz, ha z hz]
  inv_mem' {a} ha z hz := by
    show a.symm z = z
    rw [RingEquiv.symm_apply_eq, ha z hz]

abbrev algebraic_closure_Q_galois_stabilizer_arithmetic := AlgebraicClosure ℚ

abbrev intermediate_field_Q_galois_stabilizer_arithmetic := IntermediateField ℚ algebraic_closure_Q_galois_stabilizer_arithmetic

noncomputable abbrev stabilizer_of_intermediate_field (k : intermediate_field_Q_galois_stabilizer_arithmetic) := stabilizer_of_fixed_point (k : Set algebraic_closure_Q_galois_stabilizer_arithmetic)

def p_adic_power_condition {p : ℕ} [Fact p.Prime] (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p) (q : ℕ) (g : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic) : Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (g z - z ^ q)‖ < 1

end Galois

structure proper_integral_group_object_galois_stabilizer_arithmetic (F : Type) [Field F] where
  X : Over (Spec (.of F))
  grp : GrpObj X
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

attribute [instance] proper_integral_group_object_galois_stabilizer_arithmetic.grp proper_integral_group_object_galois_stabilizer_arithmetic.proper proper_integral_group_object_galois_stabilizer_arithmetic.integral

section conjunction_of_six_properties_bounded_integral_presentation
variable {F R R' : Type} [CommRing F] [CommRing R] [CommRing R']

noncomputable abbrev spec_map_of_ring_hom_galois_stabilizer_spec (i : F →+* R) : Spec (.of R) ⟶ Spec (.of F) :=
  Spec.map (CommRingCat.ofHom i)

noncomputable abbrev spec (i : F →+* R) : Over (Spec (.of F)) := Over.mk (spec_map_of_ring_hom_galois_stabilizer_spec i)

noncomputable def spec_over_morphism {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    spec i' ⟶ spec i :=
  Over.homMk (spec_map_of_ring_hom_galois_stabilizer_spec ψ) (by
    simp only [Over.mk_hom, spec_map_of_ring_hom_galois_stabilizer_spec, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h])

end conjunction_of_six_properties_bounded_integral_presentation

section Points
variable {F R R' : Type} [Field F] [CommRing R] [CommRing R']

instance (A : proper_integral_group_object_galois_stabilizer_arithmetic F) : IsCommMonObj A.X := isCommMonObj_of_isProper_of_geometricallyIntegral A.X

def tree_truncation_data (A : proper_integral_group_object_galois_stabilizer_arithmetic F) (i : F →+* R) : Type := Additive (spec i ⟶ A.X)

open MonObj in
noncomputable instance (A : proper_integral_group_object_galois_stabilizer_arithmetic F) (i : F →+* R) : AddCommGroup (tree_truncation_data A i) :=
  inferInstanceAs (AddCommGroup (Additive (spec i ⟶ A.X)))

def tree_truncation_data.hom {A : proper_integral_group_object_galois_stabilizer_arithmetic F} {i : F →+* R} (P : tree_truncation_data A i) : spec i ⟶ A.X := Additive.toMul P

noncomputable def tree_truncation_data.additive_spec_hom_left_component {A : proper_integral_group_object_galois_stabilizer_arithmetic F} {i : F →+* R} (P : tree_truncation_data A i) : Spec (.of R) ⟶ A.X.left :=
  P.hom.left

theorem tree_truncation_data.ext {A : proper_integral_group_object_galois_stabilizer_arithmetic F} {i : F →+* R} {P Q : tree_truncation_data A i} (h : P.additive_spec_hom_left_component = Q.additive_spec_hom_left_component) : P = Q :=
  Over.OverMorphism.ext (f := P.hom) (g := Q.hom) h

noncomputable def tree_truncation_data.map (A : proper_integral_group_object_galois_stabilizer_arithmetic F) {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R')
    (h : ψ.comp i = i') : tree_truncation_data A i →+ tree_truncation_data A i' where
  toFun P := Additive.ofMul (spec_over_morphism ψ h ≫ P.hom)
  map_zero' := MonObj.comp_one (spec_over_morphism ψ h)
  map_add' P Q := MonObj.comp_mul (spec_over_morphism ψ h) P.hom Q.hom

noncomputable def dim (A : proper_integral_group_object_galois_stabilizer_arithmetic F) : ℕ := ((topologicalKrullDim A.X.left).unbotD 0).toNat

end Points

variable {K : intermediate_field_Q_galois_stabilizer_arithmetic}

abbrev main_structure_unitary_approximation_setup (A : proper_integral_group_object_galois_stabilizer_arithmetic K) : Type := tree_truncation_data A (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)

theorem galois_aut_compatible (g : stabilizer_of_intermediate_field K) : (g.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic).comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic :=
  RingHom.ext fun z => g.2 z z.2

noncomputable instance (A : proper_integral_group_object_galois_stabilizer_arithmetic K) : DistribMulAction (stabilizer_of_intermediate_field K) (main_structure_unitary_approximation_setup A) where
  smul g P := tree_truncation_data.map A (g.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (galois_aut_compatible g) P
  one_smul P := by
    apply tree_truncation_data.ext
    show spec_map_of_ring_hom_galois_stabilizer_spec (RingHom.id algebraic_closure_Q_galois_stabilizer_arithmetic) ≫ P.additive_spec_hom_left_component = _
    simp [spec_map_of_ring_hom_galois_stabilizer_spec]
  mul_smul g h P := by
    apply tree_truncation_data.ext
    show spec_map_of_ring_hom_galois_stabilizer_spec ((g.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic).comp (h.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic)) ≫ P.additive_spec_hom_left_component =
      spec_map_of_ring_hom_galois_stabilizer_spec (g.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic) ≫ spec_map_of_ring_hom_galois_stabilizer_spec (h.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic) ≫ P.additive_spec_hom_left_component
    simp [spec_map_of_ring_hom_galois_stabilizer_spec]
  smul_zero g := map_zero (tree_truncation_data.map A _ (galois_aut_compatible g))
  smul_add g := map_add (tree_truncation_data.map A _ (galois_aut_compatible g))
abbrev rule_entry (K : intermediate_field_Q_galois_stabilizer_arithmetic) := HeightOneSpectrum (𝓞 K)

structure padic_data (w : rule_entry K) where
  p : ℕ
  [prime : Fact p.Prime]
  e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p
  above : ∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e ((z : K) : algebraic_closure_Q_galois_stabilizer_arithmetic)‖ < 1

attribute [instance] padic_data.prime

def derivation_structure_standard_etale_charts (w : rule_entry K) (n : ℤ) : Prop := (n : 𝓞 K) ∈ w.asIdeal

def galois_ramification_condition (w : rule_entry K) (g : stabilizer_of_intermediate_field K) : Prop := ∃ E : padic_data w, p_adic_power_condition E.e 1 g.1

def stabilizer_condition_galois_stabilizer_spec (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (w : rule_entry K) (g : stabilizer_of_intermediate_field K) : Prop :=
  ∀ (n : ℕ) (P : main_structure_unitary_approximation_setup A), ¬ derivation_structure_standard_etale_charts w n → n • P = 0 → g • P = P

def valuation_derivative_bound_linear_recurrence_and_polynomial_bounds (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (w : rule_entry K) : Prop := ∀ g, galois_ramification_condition w g → stabilizer_condition_galois_stabilizer_spec A w g

open Classical in
noncomputable def ev {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens)
    (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

structure schematization_data {F : intermediate_field_Q_galois_stabilizer_arithmetic} {X : proper_integral_group_object_galois_stabilizer_arithmetic F} {σ : F →+* ℂ} {I : Type} [Fintype I] {U : X.X.left.Opens}
    (t : I → Γ(X.X.left, U)) (u : (I → ℂ) →+ tree_truncation_data X σ) : Prop where
  surj : Function.Surjective u
  gaussians_is_gaussian : ∀ (V : X.X.left.Opens) (s : Γ(X.X.left, V)), IsOpen {z | ⊤ ≤ (u z).additive_spec_hom_left_component ⁻¹ᵁ V} ∧
    DifferentiableOn ℂ (fun z => ev (u z).additive_spec_hom_left_component V s) {z | ⊤ ≤ (u z).additive_spec_hom_left_component ⁻¹ᵁ V}
  mem : ⊤ ≤ (u 0).additive_spec_hom_left_component ⁻¹ᵁ U
  deriv : HasFDerivAt (fun z i => ev (u z).additive_spec_hom_left_component U (t i)) (ContinuousLinearMap.id ℂ (I → ℂ)) 0

end galois_stabilizer_spec
