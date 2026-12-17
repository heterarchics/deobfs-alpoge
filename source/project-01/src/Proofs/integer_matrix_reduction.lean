import Proofs.abelian_variety_l_function
import Proofs.group_object_morphism_lift

set_option autoImplicit false
noncomputable section
namespace complex_torus_lattice.P.mod_reduction_torsion_compatibility
open abelian_variety_computability CategoryTheory AlgebraicGeometry MonObj Module Matrix Multiplicative
open matrix_quadratic_forms_2 (abelian_variety_multiplicative_structure frobenius_energy_measure is_isomorphism_of_additive_map)

section
variable {α β κ : Type}

theorem mod_reduction_mul [Fintype β] (n : ℕ+) (x : Matrix α β modular_family_torsion) (y : Matrix β κ modular_family_torsion) : decode_index n (x * y) = decode_index n x * decode_index n y :=
  Matrix.map_mul (f := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp modular_family_torsion.subtype)

theorem mod_reduction_int_matrix (n : ℕ+) (a : Matrix α β ℤ) : decode_index n (integer_matrix_cocycle modular_family_torsion a) = integer_matrix_cocycle (ZMod n) a := by
  ext i j
  exact map_intCast ((Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp modular_family_torsion.subtype) _

theorem matrix_eq_of_mod_all [Fintype β] [DecidableEq β] {x y : Matrix α β modular_family_torsion} (h : ∀ n p, decode_index n x *ᵥ p = decode_index n y *ᵥ p) : x = y := by
  ext i j n
  exact congrFun (congrFun (Matrix.ext_iff_mulVec.2 (h n)) i) j

theorem int_matrix_vec_mul_commute_reduction (R : Type) [Ring R] [Fintype β] (a : Matrix α β ℤ) (m : β → ℤ) :
    (integer_matrix_cocycle R a *ᵥ fun i => (m i : R)) = fun i => ((a *ᵥ m) i : R) := by
  funext i
  simp [mulVec, dotProduct]

theorem submodule_smul_eq_map [Fintype α] [Fintype β] [DecidableEq β] {a : Matrix α β ℤ} {a' : Matrix β α ℤ} {δ : ℕ} (h : a' * a = δ • 1)
    {x : β → ℝ} {m : α → ℤ} (k : integer_matrix_cocycle ℝ a *ᵥ x = fun i => (m i : ℝ)) : δ • x = fun i => ((a' *ᵥ m) i : ℝ) := by
  have o : integer_matrix_cocycle ℝ (δ • (1 : Matrix β β ℤ)) = δ • (1 : Matrix β β ℝ) :=
    (map_nsmul (Int.castRingHom ℝ).mapMatrix δ 1).trans (congrArg (δ • ·) (map_one (Int.castRingHom ℝ).mapMatrix))
  rw [← int_matrix_vec_mul_commute_reduction, ← k, mulVec_mulVec, ← int_matrix_cast_mul, h, o, smul_mulVec, one_mulVec]

theorem rational_matrix_vec_mul_real [Fintype β] (a : Matrix α β ℤ) (m : β → ℤ) (n : ℕ+) :
    (fun i => (((integer_matrix_cocycle ℝ a *ᵥ fun i => (((m i / n : ℚ)) : ℝ)) i : ℝ) : ℂ)) = fun i => ((((a *ᵥ m) i / n : ℚ)) : ℂ) := by
  funext i
  simp [mulVec, dotProduct, Finset.sum_div, mul_div_assoc]

end

variable {K : intermediate_field_Q_abelian_variety_classification} {A B : proper_integral_group_scheme K} {g g' : ℕ} {e : algebraic_closure_Q_abelian_variety_classification →+* ℂ}

def ad (P : main_structure_unitary_approximation_setup A) : galois_stabilizer_spec.main_structure_unitary_approximation_setup (to_algebra_object A) := Additive.ofMul P

def induced_add_monoid_hom_on_divisors (f : A.toGrp ⟶ B.toGrp) : galois_stabilizer_spec.main_structure_unitary_approximation_setup (to_algebra_object A) →+ galois_stabilizer_spec.main_structure_unitary_approximation_setup (to_algebra_object B) :=
  AddMonoidHom.mk' (fun P => ad (A := B) (P.hom ≫ f.hom.hom)) fun P Q => group_hom_preserves_multiplication_on_points f P.hom Q.hom

theorem induced_divisor_map_is_add_monoid_hom (f : A.toGrp ⟶ B.toGrp) : is_isomorphism_of_additive_map (induced_add_monoid_hom_on_divisors f) :=
  ⟨Limits.pullback.fst _ _ ≫ f.hom.hom.left, ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (CategoryTheory.Over.w f.hom.hom))).trans Limits.pullback.condition, fun P s h _ => by
      rw [← Category.assoc, h]
      rfl⟩

theorem induced_divisor_map_commutes_with_smul (f : A.toGrp ⟶ B.toGrp) (s : galois_stabilizer_spec.stabilizer_of_intermediate_field K) (P : galois_stabilizer_spec.main_structure_unitary_approximation_setup (to_algebra_object A)) :
    induced_add_monoid_hom_on_divisors f (s • P) = s • induced_add_monoid_hom_on_divisors f P :=
  Category.assoc (galois_stabilizer_spec.spec_over_morphism _ (galois_stabilizer_spec.galois_aut_compatible s)) P.hom f.hom.hom

theorem inj : Function.Injective (galois_stabilizer_spec.valuation_ring_structure.map (to_algebra_object A) e rfl : galois_stabilizer_spec.main_structure_unitary_approximation_setup (to_algebra_object A) →+ _) :=
  axiom_bundle.map_injective_for_fields (lattice_reindexing_linear_maps.finite_cover_structure.embed_real_vector (to_algebra_object A)) e rfl

variable {Φ : dual_basis_structure_galois_valuation_descent A g} {Φ' : dual_basis_structure_galois_valuation_descent B g'} {F : abelian_variety_multiplicative_structure (to_algebra_object A) e g} {F' : abelian_variety_multiplicative_structure (to_algebra_object B) e g'}
  {φ ψ : galois_stabilizer_spec.main_structure_unitary_approximation_setup (to_algebra_object A) →+ galois_stabilizer_spec.main_structure_unitary_approximation_setup (to_algebra_object B)} {a : Matrix (frobenius_energy_measure g') (frobenius_energy_measure g) ℤ}

variable (Φ Φ' φ a) in
def subalgebra_closure_properties : Prop := ∀ n p, φ (ad (Φ.t n (ofAdd p))) = ad (Φ'.t n (ofAdd (integer_matrix_cocycle (ZMod n) a *ᵥ p)))

theorem torsion_map_compatibility (h : lower_bound_set F F' φ a)
    (t : ∀ (n : ℕ+) (m : frobenius_energy_measure g → ℤ), Φ.t n (ofAdd fun i => (m i : ZMod n)) = (F.torsion fun i => m i / n).hom)
    (t' : ∀ (n : ℕ+) (m : frobenius_energy_measure g' → ℤ), Φ'.t n (ofAdd fun i => (m i : ZMod n)) = (F'.torsion fun i => m i / n).hom) :
    subalgebra_closure_properties Φ Φ' φ a := fun n p => by
  choose m hm using fun i => ZMod.intCast_surjective (p i)
  obtain rfl : (fun i => (m i : ZMod n)) = p := funext hm
  have k : φ (F.torsion fun i => m i / n) = F'.torsion fun i => (a *ᵥ m) i / n := inj (e := e) (by
    rw [h _ (fun i => ((m i / n : ℚ) : ℝ)) ((F.map_torsion _).trans (by simp only [Complex.ofReal_ratCast])),
      F'.map_torsion, rational_matrix_vec_mul_real])
  exact (congrArg (fun P => φ (ad P)) (t n m)).trans (k.trans (congrArg ad ((congrArg (fun q => Φ'.t n (ofAdd q))
    (int_matrix_vec_mul_commute_reduction (ZMod n) a m)).trans (t' n _))).symm)

theorem ad_equiv_t_scalar_action (Φ : dual_basis_structure_galois_valuation_descent A g) (s : stabilizer_of_intermediate_field K) (n : ℕ+) (p) :
    implies_4 s • ad (Φ.t n (ofAdd p)) = ad (Φ.t n (ofAdd (decode_index n (Φ.L.ρ s) *ᵥ p))) := Φ.law s n p

theorem rho_intertwining_via_torsion_compatibility (h : subalgebra_closure_properties Φ Φ' φ a) (s : stabilizer_of_intermediate_field K) (k : ∀ P, φ (implies_4 s • P) = implies_4 s • φ P) :
    integer_matrix_cocycle modular_family_torsion a * Φ.L.ρ s = Φ'.L.ρ s * integer_matrix_cocycle modular_family_torsion a := matrix_eq_of_mod_all fun n p => by
  have := k (ad (Φ.t n (ofAdd p)))
  rw [ad_equiv_t_scalar_action, h, h, ad_equiv_t_scalar_action] at this
  have : integer_matrix_cocycle (ZMod n) a *ᵥ decode_index n (Φ.L.ρ s) *ᵥ p = decode_index n (Φ'.L.ρ s) *ᵥ integer_matrix_cocycle (ZMod n) a *ᵥ p := (Φ'.unit_product_from_list n).1 this
  rw [mod_reduction_mul, mod_reduction_mul, mod_reduction_int_matrix, ← mulVec_mulVec, ← mulVec_mulVec, this]

theorem torsion_determines_map_uniqueness (Φ : dual_basis_structure_galois_valuation_descent A g) (h : is_isomorphism_of_additive_map φ) (k : is_isomorphism_of_additive_map ψ)
    (z : ∀ n p, φ (ad (Φ.t n (ofAdd p))) = ψ (ad (Φ.t n (ofAdd p)))) : φ = ψ :=
  matrix_quadratic_forms_2.equivariant_map_unique_on_torsion h k fun P t => by
    obtain ⟨n, n₀, hn⟩ := t.exists_nsmul_eq_zero
    obtain ⟨p, hp⟩ := ((Φ.unit_product_from_list ⟨n, n₀⟩).2 P).2 hn
    have := z ⟨n, n₀⟩ p.toAdd
    rw [ofAdd_toAdd, hp] at this
    exact this

theorem equivariant_map_commutes_with_smul_mod_reduction_torsion_compatibility (p : is_isomorphism_of_additive_map φ) (h : subalgebra_closure_properties Φ Φ' φ a) (c : ∀ s, integer_matrix_cocycle modular_family_torsion a * Φ.L.ρ s = Φ'.L.ρ s * integer_matrix_cocycle modular_family_torsion a)
    (s : galois_stabilizer_spec.stabilizer_of_intermediate_field K) (P : galois_stabilizer_spec.main_structure_unitary_approximation_setup (to_algebra_object A)) : φ (s • P) = s • φ P := by
  obtain ⟨s, rfl⟩ : ∃ s', implies_4 s' = s := ⟨{ s.1 with commutes' := fun z => s.2 z z.2 }, rfl⟩
  have := torsion_determines_map_uniqueness Φ (axiom_bundle.galois_pullback_actions.galois_equivariance_of_morphism p (implies_4 s)⁻¹) p fun n q => by
    change (implies_4 s)⁻¹ • φ ((implies_4 s)⁻¹⁻¹ • _) = φ _
    rw [inv_inv, inv_smul_eq_iff, ad_equiv_t_scalar_action, h, h, ad_equiv_t_scalar_action, mulVec_mulVec, mulVec_mulVec, ← mod_reduction_int_matrix, ← mod_reduction_mul, ← mod_reduction_mul, c]
  have : (implies_4 s)⁻¹ • φ ((implies_4 s)⁻¹⁻¹ • P) = φ P := DFunLike.congr_fun this P
  rw [← this, inv_inv, smul_inv_smul]

theorem torsion_annihilation_of_kernel_element (h : lower_bound_set F F' φ a) {δ : ℕ} (i : vanishing_degree_property a δ) {P : galois_stabilizer_spec.main_structure_unitary_approximation_setup (to_algebra_object A)} (z : φ P = 0) : δ • P = 0 := by
  obtain ⟨-, a', ha⟩ := i
  obtain ⟨w, hw⟩ := F.schematization_data_2.surj (galois_stabilizer_spec.valuation_ring_structure.map (to_algebra_object A) e rfl P)
  obtain ⟨x, rfl⟩ := F.period_complex.2.2 w
  have k := h P x hw.symm
  rw [z, map_zero] at k
  obtain ⟨m, hm⟩ := (F'.kernel _).1 k.symm
  have hx : integer_matrix_cocycle ℝ a *ᵥ x = fun i => (m i : ℝ) := F'.period_complex.2.1 (hm.trans (by simp only [Complex.ofReal_intCast]))
  refine inj (e := e) ?_
  rw [map_nsmul, ← hw, ← map_nsmul, map_zero]
  refine (F.kernel _).2 ⟨a' *ᵥ m, ?_⟩
  beta_reduce
  rw [← mulVec_smul]
  congr 1
  funext l
  have := congrArg Complex.ofReal (congrFun (submodule_smul_eq_map ha hx) l)
  simpa only [Pi.smul_apply, nsmul_eq_mul, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_intCast] using this

end complex_torus_lattice.P.mod_reduction_torsion_compatibility

open complex_torus_lattice.P.mod_reduction_torsion_compatibility CategoryTheory in
theorem complex_torus_lattice.P.dual_torsion_pairing_from_product_properties (_ : complex_torus_lattice.restricted_product_properties) (lin : complex_torus_lattice.matrix_extension_degree_bound) : complex_torus_lattice.dual_torsion_pairing := by
  intro K _ A B e g g' Φ Φ' ⟨F, j, _, t⟩ ⟨F', j', _, t'⟩
  have := A.proper
  have := A.integral
  have := B.proper
  have := B.integral
  obtain ⟨l₁, l₂⟩ := lin K A B e g g' F F'
  refine ⟨fun f => ?_, fun a ha => ?_, fun f f' a h h' => ?_, exists_group_element_adding_function abelian_variety_computability.algebraic_closure_Q_abelian_variety_classification⟩
  · obtain ⟨a, c, r⟩ := l₂ _ (induced_divisor_map_is_add_monoid_hom f)
    have m := torsion_map_compatibility r t t'
    refine ⟨a, ⟨by rw [j, j']; exact c, fun s _ => rho_intertwining_via_torsion_compatibility m s (induced_divisor_map_commutes_with_smul f _)⟩, m, fun δ i P hP => ?_⟩
    exact torsion_annihilation_of_kernel_element r i (P := ad P) hP
  · obtain ⟨φ, p, r⟩ := l₁ a (by rw [← j, ← j']; exact ha.1)
    have m := torsion_map_compatibility r t t'
    obtain ⟨f, hf⟩ := axiom_bundle.structure_dominance_transitive_closure.galois_morphism_induces_map (A := lattice_reindexing_linear_maps.finite_cover_structure.embed_real_vector (to_algebra_object A)) (B := lattice_reindexing_linear_maps.finite_cover_structure.embed_real_vector (to_algebra_object B)) (φ := φ)
      ⟨p, equivariant_map_commutes_with_smul_mod_reduction_torsion_compatibility p m fun s => ha.2 s trivial⟩
    obtain ⟨u, hu⟩ := tensor_lift_to_omega abelian_variety_computability.algebraic_closure_Q_abelian_variety_classification (G := A.toGrp) (H := B.toGrp) f fun P Q =>
      (hf (ad P + ad Q : galois_stabilizer_spec.main_structure_unitary_approximation_setup (to_algebra_object A))).symm.trans ((congrArg galois_stabilizer_spec.valuation_ring_structure.hom (φ.map_add (ad P) (ad Q))).trans
        (congrArg₂ (fun x y : galois_stabilizer_spec.main_structure_unitary_approximation_setup (to_algebra_object B) => (x + y).hom) (hf (ad P)) (hf (ad Q))))
    refine ⟨u, fun n q => ?_⟩
    rw [hu]
    exact (hf (ad _)).symm.trans (m n q)
  · have := torsion_determines_map_uniqueness Φ (induced_divisor_map_is_add_monoid_hom f) (induced_divisor_map_is_add_monoid_hom f') fun n q => (h n q).trans (h' n q).symm
    exact group_morphism_injective_on_underlying (axiom_bundle.structure_dominance_transitive_closure.away_ring_hom_ext (A := lattice_reindexing_linear_maps.finite_cover_structure.embed_real_vector (to_algebra_object A)) (B := lattice_reindexing_linear_maps.finite_cover_structure.embed_real_vector (to_algebra_object B)) fun P => DFunLike.congr_fun this P)
