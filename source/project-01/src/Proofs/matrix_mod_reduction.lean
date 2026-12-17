import Proofs.abelian_variety_l_function

set_option autoImplicit false
noncomputable section
namespace complex_torus_lattice.P.compatible_tau_lie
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

theorem rational_matrix_vec_mul_real [Fintype β] (a : Matrix α β ℤ) (m : β → ℤ) (n : ℕ+) :
    (fun i => (((integer_matrix_cocycle ℝ a *ᵥ fun i => (((m i / n : ℚ)) : ℝ)) i : ℝ) : ℂ)) = fun i => ((((a *ᵥ m) i / n : ℚ)) : ℂ) := by
  funext i
  simp [mulVec, dotProduct, Finset.sum_div, mul_div_assoc]

end

variable {K : intermediate_field_Q_abelian_variety_classification} {A B : proper_integral_group_scheme K} {g g' : ℕ} {e : algebraic_closure_Q_abelian_variety_classification →+* ℂ}

def ad (P : main_structure_unitary_approximation_setup A) : galois_stabilizer_spec.main_structure_unitary_approximation_setup (to_algebra_object A) := Additive.ofMul P

theorem inj : Function.Injective (galois_stabilizer_spec.valuation_ring_structure.map (to_algebra_object A) e rfl : galois_stabilizer_spec.main_structure_unitary_approximation_setup (to_algebra_object A) →+ _) :=
  axiom_bundle.map_injective_for_fields (lattice_reindexing_linear_maps.finite_cover_structure.embed_real_vector (to_algebra_object A)) e rfl

variable {Φ : dual_basis_structure_galois_valuation_descent A g} {Φ' : dual_basis_structure_galois_valuation_descent B g'} {F : abelian_variety_multiplicative_structure (to_algebra_object A) e g} {F' : abelian_variety_multiplicative_structure (to_algebra_object B) e g'}
  {φ : galois_stabilizer_spec.main_structure_unitary_approximation_setup (to_algebra_object A) →+ galois_stabilizer_spec.main_structure_unitary_approximation_setup (to_algebra_object B)} {a : Matrix (frobenius_energy_measure g') (frobenius_energy_measure g) ℤ}

theorem torsion_map_compatibility (h : lower_bound_set F F' φ a)
    (t : ∀ (n : ℕ+) (m : frobenius_energy_measure g → ℤ), Φ.t n (ofAdd fun i => (m i : ZMod n)) = (F.torsion fun i => m i / n).hom)
    (t' : ∀ (n : ℕ+) (m : frobenius_energy_measure g' → ℤ), Φ'.t n (ofAdd fun i => (m i : ZMod n)) = (F'.torsion fun i => m i / n).hom)
    (n : ℕ+) (p : frobenius_energy_measure g → ZMod n) :
    φ (ad (Φ.t n (ofAdd p))) = ad (Φ'.t n (ofAdd (integer_matrix_cocycle (ZMod n) a *ᵥ p))) := by
  choose m hm using fun i => ZMod.intCast_surjective (p i)
  obtain rfl : (fun i => (m i : ZMod n)) = p := funext hm
  have k : φ (F.torsion fun i => m i / n) = F'.torsion fun i => (a *ᵥ m) i / n := inj (e := e) (by
    rw [h _ (fun i => ((m i / n : ℚ) : ℝ)) ((F.map_torsion _).trans (by simp only [Complex.ofReal_ratCast])),
      F'.map_torsion, rational_matrix_vec_mul_real])
  exact (congrArg (fun P => φ (ad P)) (t n m)).trans (k.trans (congrArg ad ((congrArg (fun q => Φ'.t n (ofAdd q))
    (int_matrix_vec_mul_commute_reduction (ZMod n) a m)).trans (t' n _))).symm)

theorem ad_equiv_t_scalar_action (Φ : dual_basis_structure_galois_valuation_descent A g) (s : stabilizer_of_intermediate_field K) (n : ℕ+) (p) :
    implies_4 s • ad (Φ.t n (ofAdd p)) = ad (Φ.t n (ofAdd (decode_index n (Φ.L.ρ s) *ᵥ p))) := Φ.law s n p

end complex_torus_lattice.P.compatible_tau_lie

open complex_torus_lattice.P.compatible_tau_lie Matrix Multiplicative in
theorem complex_torus_lattice.P.nilpotent_ideal_membership (_ : complex_torus_lattice.restricted_product_properties) (lin : complex_torus_lattice.matrix_extension_degree_bound) : complex_torus_lattice.L_function_equivalence := by
  intro K _ A B e g g' Φ Φ' ⟨F, j, _, t⟩ ⟨F', j', _, t'⟩ s a ha
  obtain ⟨l₁, l₂⟩ := lin K A B e g g' F F'
  obtain ⟨φ, p, r⟩ := l₁ a (by rw [← j, ← j']; exact ha.1)
  obtain ⟨a', c, r'⟩ := l₂ _ (axiom_bundle.galois_pullback_actions.galois_equivariance_of_morphism p (implies_4 s))
  refine ⟨a', ⟨by rw [j, j']; exact c, fun x hx => ?_⟩, matrix_eq_of_mod_all fun n q => ?_⟩
  · obtain rfl := Subgroup.mem_bot.1 hx
    simp
  · have h1 := torsion_map_compatibility r' t t' n (decode_index n (Φ.L.ρ s) *ᵥ q)
    rw [← ad_equiv_t_scalar_action Φ s n q] at h1
    change implies_4 s • φ ((implies_4 s)⁻¹ • implies_4 s • ad (Φ.t n (ofAdd q))) = _ at h1
    rw [inv_smul_smul, torsion_map_compatibility r t t', ad_equiv_t_scalar_action] at h1
    have k := (Φ'.unit_product_from_list n).1 h1
    rw [mod_reduction_mul, mod_reduction_mul, mod_reduction_int_matrix, mod_reduction_int_matrix, ← mulVec_mulVec, ← mulVec_mulVec]
    exact k
