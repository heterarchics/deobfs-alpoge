import Proofs.galois_stabilizer_arithmetic_2

namespace kz_exponential_property

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain galois_stabilizer_arithmetic
section Points
variable {F R R' : Type} [CommRing F] [CommRing R] [CommRing R']

noncomputable abbrev spec_map_of_ring_hom_galois_stabilizer_spec (i : F →+* R) : Spec (.of R) ⟶ Spec (.of F) :=
  Spec.map (CommRingCat.ofHom i)

noncomputable abbrev spec (i : F →+* R) : Over (Spec (.of F)) := Over.mk (spec_map_of_ring_hom_galois_stabilizer_spec i)

noncomputable def spec_over_morphism {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    spec i' ⟶ spec i :=
  Over.homMk (spec_map_of_ring_hom_galois_stabilizer_spec ψ) (by
    simp only [Over.mk_hom, spec_map_of_ring_hom_galois_stabilizer_spec, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h])

end Points

section Points
variable {F R R' : Type} [Field F] [CommRing R] [CommRing R']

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

variable {K F : intermediate_field_Q_galois_stabilizer_arithmetic}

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

noncomputable def index_shift_fn (w : rule_entry K) : ℕ := Nat.card (𝓞 K ⧸ w.asIdeal)

def galois_ramification_condition (w : rule_entry K) (g : stabilizer_of_intermediate_field K) : Prop := ∃ E : padic_data w, p_adic_power_condition E.e 1 g.1

variable [NumberField K]
end kz_exponential_property
