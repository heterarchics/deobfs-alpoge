import Proofs.galois_action_dual_pair
import Proofs.torsion_map_linearity

set_option autoImplicit false
noncomputable section
namespace complex_torus_lattice.P.duality_torsion_map_linearity
open abelian_variety_computability CategoryTheory AlgebraicGeometry MonObj complex_torus_lattice Matrix

variable {K : intermediate_field_Q_abelian_variety_classification} {A B : proper_integral_group_scheme K} {g g' : ℕ}

theorem duality_implies_property_X (Φ : dual_basis_structure_galois_valuation_descent A g) (Φ' : dual_basis_structure_galois_valuation_descent B g') (X : ℕ)
    (hD : Dual (G := A.toGrp) (H := B.toGrp) Φ.t Φ'.t (Hom Φ.L Φ'.L ⊤)) (hT : uniform_intertwining_mod_n Φ.L Φ'.L X) :
    torsion_map_power_factorization X A B := by
  obtain ⟨N, valuation_bound_submodule, hNX, hN⟩ := hT
  refine ⟨N, valuation_bound_submodule, hNX, fun n hn φ hφ h_extra_63 => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ+, (m : ℕ) = n := ⟨⟨n, Nat.pos_of_ne_zero hn⟩, rfl⟩
  have h_g_d_c : ∀ p, Φ.t m (Multiplicative.ofAdd p) ^ (m : ℕ) = 1 :=
    fun p => ((Φ.unit_product_from_list m).2 _).1 (MonoidHom.mem_range.2 ⟨_, rfl⟩)
  obtain ⟨M, hM⟩ := torsion_map_is_linear (Φ.t m) (Φ'.t m) (Φ.unit_product_from_list m).2 (Φ'.unit_product_from_list m).1 (Φ'.unit_product_from_list m).2 hφ
  have hc : ∀ s, M * decode_index m (Φ.L.ρ s) = decode_index m (Φ'.L.ρ s) * M := by
    intro s
    refine matrix_injective_duality_torsion_map_linearity (Φ'.t m) (Φ'.unit_product_from_list m).1 fun p => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← hM, ← Φ'.law, ← hM, ← Φ.law]
    exact h_extra_63 s _ (h_g_d_c p)
  obtain ⟨a, haU, ha⟩ := hN m M hc
  obtain ⟨f, hf⟩ := hD.mor a haU
  refine ⟨f, fun P hP => ?_⟩
  obtain ⟨y, rfl⟩ := MonoidHom.mem_range.1 (((Φ.unit_product_from_list m).2 P).2 hP)
  obtain ⟨p, rfl⟩ : ∃ p, Multiplicative.ofAdd p = y := ⟨Multiplicative.toAdd y, rfl⟩
  refine (hf m p).trans ?_
  rw [ha, smul_mulVec, ofAdd_nsmul, map_pow, ← hM]

theorem self_duality_implies_property_X (Φ : dual_basis_structure_galois_valuation_descent A g) (X : ℕ)
    (hD : Dual (G := A.toGrp) (H := A.toGrp) Φ.t Φ.t (Hom Φ.L Φ.L ⊤)) (hI : structure_dominance_transitive_closure Φ.L X) :
    sign_type_decomposition_exists_sign_decomposition_obstruction X A := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ+, (m : ℕ) = n := ⟨⟨n, Nat.pos_of_ne_zero hn⟩, rfl⟩
  obtain ⟨N, valuation_bound_submodule, hNX, hN⟩ := hI m
  refine ⟨N, valuation_bound_submodule, hNX, fun φ hφ directed_by_r => ?_⟩
  have h_g_d_c : ∀ p, Φ.t m (Multiplicative.ofAdd p) ^ (m : ℕ) = 1 :=
    fun p => ((Φ.unit_product_from_list m).2 _).1 (MonoidHom.mem_range.2 ⟨_, rfl⟩)
  obtain ⟨M, hM⟩ := torsion_map_is_linear (Φ.t m) (Φ.t m) (Φ.unit_product_from_list m).2 (Φ.unit_product_from_list m).1 (Φ.unit_product_from_list m).2 hφ
  have hc : ∀ u ∈ Hom Φ.L Φ.L ⊤, M * integer_matrix_cocycle (ZMod m) u = integer_matrix_cocycle (ZMod m) u * M := by
    intro u hu
    obtain ⟨f, hf⟩ := hD.mor u hu
    refine matrix_injective_duality_torsion_map_linearity (Φ.t m) (Φ.unit_product_from_list m).1 fun p => ?_
    have h1 := hf m (M *ᵥ p)
    have h2 := hf m p
    have h3 := directed_by_r f (Φ.t m (Multiplicative.ofAdd p)) (h_g_d_c p)
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← hM, ← h1, ← hM, ← h2]
    exact h3
  obtain ⟨l, hl⟩ := hN M hc
  refine ⟨l, fun P hP => ?_⟩
  obtain ⟨y, rfl⟩ := MonoidHom.mem_range.1 (((Φ.unit_product_from_list m).2 P).2 hP)
  obtain ⟨p, rfl⟩ : ∃ p, Multiplicative.ofAdd p = y := ⟨Multiplicative.toAdd y, rfl⟩
  rw [hM, ← map_pow, ← ofAdd_nsmul, ← smul_mulVec, hl]
  clear hl
  induction l with
  | nil => simp
  | cons s l ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons, add_mulVec, ofAdd_add, map_mul]
    rw [ih, Φ.law]

end complex_torus_lattice.P.duality_torsion_map_linearity

theorem complex_torus_lattice.P.cross_dual_property_holds : complex_torus_lattice.cross_dual_property := fun _ _ _ _ _ _ Φ Φ' X =>
  ⟨complex_torus_lattice.P.duality_torsion_map_linearity.duality_implies_property_X Φ Φ' X, complex_torus_lattice.P.duality_torsion_map_linearity.self_duality_implies_property_X Φ X⟩
