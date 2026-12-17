import Proofs.galois_action_dual_pair

set_option autoImplicit false
noncomputable section
namespace complex_torus_lattice.P.torsion_subgroup_surjectivity
open abelian_variety_computability CategoryTheory MonObj Matrix Multiplicative

variable {K : intermediate_field_Q_abelian_variety_classification} {A : proper_integral_group_scheme K} {g : ℕ}

def pre (Φ : dual_basis_structure_galois_valuation_descent A g) (n : ℕ+) (H : Subgroup (main_structure_unitary_approximation_setup A)) : AddSubgroup (matrix_quadratic_form_bounds.fin_g_coproduct g → ZMod n) where
  carrier := {p | Φ.t n (ofAdd p) ∈ H}
  zero_mem' := by
    show Φ.t n (ofAdd 0) ∈ H
    rw [ofAdd_zero, map_one]; exact H.one_mem
  add_mem' {a b} ha hb := by
    show Φ.t n (ofAdd (a + b)) ∈ H
    rw [ofAdd_add, map_mul]; exact H.mul_mem ha hb
  neg_mem' {a} ha := by
    show Φ.t n (ofAdd (-a)) ∈ H
    rw [ofAdd_neg, map_inv]; exact H.inv_mem ha

theorem stab_u (Φ : dual_basis_structure_galois_valuation_descent A g) (n : ℕ+) (H : Subgroup (main_structure_unitary_approximation_setup A)) (h : ∀ P ∈ H, ∀ s, H_det_one s P ∈ H) :
    Stab Φ.L n (pre Φ n H) := fun s p hp => by
  show Φ.t n (ofAdd (decode_index n (Φ.L.ρ s) *ᵥ p)) ∈ H
  rw [← Φ.law]; exact h _ hp s

theorem scaled_y0 (Φ : dual_basis_structure_galois_valuation_descent A g) (n : ℕ+) (P : main_structure_unitary_approximation_setup A) (hP : P ^ (n : ℕ) = 1) : ∃ p, Φ.t n (ofAdd p) = P := by
  obtain ⟨x, hx⟩ := MonoidHom.mem_range.1 (((Φ.unit_product_from_list n).2 P).2 hP)
  exact ⟨toAdd x, by rw [ofAdd_toAdd]; exact hx⟩

theorem tor (Φ : dual_basis_structure_galois_valuation_descent A g) (n : ℕ+) (p : matrix_quadratic_form_bounds.fin_g_coproduct g → ZMod n) : Φ.t n (ofAdd p) ^ (n : ℕ) = 1 :=
  ((Φ.unit_product_from_list n).2 _).1 (MonoidHom.mem_range.2 ⟨_, rfl⟩)

theorem _root_.complex_torus_lattice.P.subgroup_dual_property_holds : complex_torus_lattice.subgroup_dual_property := by
  intro K _ A _ g Φ X hD hS hP n hn H hH
  obtain ⟨m, rfl⟩ : ∃ m : ℕ+, (m : ℕ) = n := ⟨⟨n, Nat.pos_of_ne_zero hn⟩, rfl⟩
  have hst := stab_u Φ m H (fun P h s => (hH P h).2 s)
  obtain ⟨theta_nonvanishing_bound, -, -, valuation_bound_submodule, h_submodule_prop, -⟩ := hS 1 ⊥ (fun s p hp => by
    rw [AddSubgroup.mem_bot] at hp ⊢; rw [hp, Matrix.mulVec_zero])
  have hX : 1 ≤ X := le_trans valuation_bound_submodule h_submodule_prop
  by_cases hpr : (m : ℕ).Prime ∧ X < m
  · obtain ⟨u, hu, h1, h2⟩ := hP m (pre Φ m H) hst hpr.1 hpr.2
    obtain ⟨f, hf⟩ := hD.mor u hu
    refine ⟨1, f, one_pos, hX, ?_, ?_, fun _ _ P h_height_bound_22 => ?_⟩
    · intro P h_find_spec_5
      obtain ⟨p, rfl⟩ := scaled_y0 Φ m P h_find_spec_5
      exact (congrArg (· ∈ H) (hf m p)).mpr (h1 p)
    · intro P h_height_bound_22
      obtain ⟨p, rfl⟩ := scaled_y0 Φ m P (hH P h_height_bound_22).1
      refine ⟨Φ.t m (ofAdd p), tor Φ m p, ?_⟩
      rw [pow_one]
      exact (hf m p).trans (congrArg (fun x => Φ.t m (ofAdd x)) (h2 p h_height_bound_22))
    · obtain ⟨p, rfl⟩ := scaled_y0 Φ m P (hH P h_height_bound_22).1
      exact (hf m p).trans (congrArg (fun x => Φ.t m (ofAdd x)) (h2 p h_height_bound_22))
  · obtain ⟨N, u, hu, hN, hNX, h1, h2⟩ := hS m (pre Φ m H) hst
    obtain ⟨f, hf⟩ := hD.mor u hu
    refine ⟨N, f, hN, hNX, ?_, ?_, fun h_coeff_eq_13 h2' => absurd ⟨h_coeff_eq_13, h2'⟩ hpr⟩
    · intro P h_find_spec_5
      obtain ⟨p, rfl⟩ := scaled_y0 Φ m P h_find_spec_5
      exact (congrArg (· ∈ H) (hf m p)).mpr (h1 p)
    · intro P h_height_bound_22
      obtain ⟨p, rfl⟩ := scaled_y0 Φ m P (hH P h_height_bound_22).1
      obtain ⟨q, hq⟩ := h2 p h_height_bound_22
      refine ⟨Φ.t m (ofAdd q), tor Φ m q, ?_⟩
      rw [← map_pow (Φ.t m), ← ofAdd_nsmul, ← hq]
      exact hf m q

end complex_torus_lattice.P.torsion_subgroup_surjectivity
