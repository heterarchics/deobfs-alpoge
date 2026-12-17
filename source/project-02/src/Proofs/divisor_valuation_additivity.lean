import Proofs.transcendental_pair_degree
import Proofs.valuation_bound_algebra

noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding.transcendence_and_valuation
open reduced_basis_valuation IntermediateField valuation_bounds_and_frames
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [alg_closed_char_zero_with_transcendental_ext k K] (L : conjecture_bundle_reduced_basis_valuation)

omit [alg_closed_char_zero_with_transcendental_ext k K] in
theorem valuation_additivity_transcendence_and_valuation (a b : ℤ) (D1 D2 : divisor_data k K) :
    divisor_data.degree_2 (a • D1 + b • D2) = a * D1.degree_2 + b * D2.degree_2 := by
  unfold divisor_data.degree_2
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_smul_index' (fun _ => rfl), Finsupp.sum_smul_index' (fun _ => rfl)]
  simp only [Finsupp.sum, smul_eq_mul, Finset.mul_sum]

omit [alg_closed_char_zero_with_transcendental_ext k K] in
theorem derivation_nonneg (D : divisor_data k K) (h : 0 ≤ D) : 0 ≤ D.degree_2 :=
  Finset.sum_nonneg fun P _ => by simpa using Finsupp.le_def.mp h P

include L

theorem valuation_pow_multiple {P : valuation_subring_data_reduced_basis_valuation k K} {a : ℤ} {f : K} (h : P.upper_tail_sup a f) (m : ℕ) :
    P.upper_tail_sup (m * a) (f ^ m) := by
  induction m with
  | zero => simpa using zero_algebraMap L P 1
  | succ m ih =>
    rw [pow_succ]
    have := field_valuation_mul L ih h
    push_cast
    convert this using 2; ring

theorem transcendence_degree_le {x y : K} (hP : height_axioms_hold_transcendence_main_implications) (hxc : ∀ c : k, x ≠ algebraMap k K c)
    (htop : adjoin k ({x, y} : Set K) = ⊤) (n : ℕ) (hN : Module.finrank k⟮x⟯ K ≤ n)
    (hy : element_degree_as_nat k y ≤ n) : genus_2 k K ≤ n ^ 2 := by
  have hPl := hP k K
  obtain ⟨hrk, hpos⟩ := hPl.rank x hxc
  obtain ⟨search_witness, root_system_nonneg, h_degree_le_5, hxE⟩ := (hPl.le x (element_degree_as_nat k x)).mp le_rfl
  obtain ⟨diophantine_approximation_structure_galois_descent_iterated_boun, h_iterated_bounds_2, approx_bound, h_y_witness⟩ := (hPl.le y (element_degree_as_nat k y)).mp le_rfl
  have h_degree_le : element_degree_as_nat k x ≤ search_witness.degree_2.toNat :=
    (hPl.le x _).mpr ⟨search_witness, root_system_nonneg, Int.self_le_toNat _, hxE⟩
  set N := Module.finrank k⟮x⟯ K with card_def_2
  set g := genus_2 k K with hg
  have h_pairing_nonneg_2 : 0 ≤ diophantine_approximation_structure_galois_descent_iterated_boun.degree_2 := derivation_nonneg diophantine_approximation_structure_galois_descent_iterated_boun h_iterated_bounds_2
  let E : divisor_data k K := ((2 * g : ℕ) : ℤ) • search_witness + ((N : ℤ) - 1) • diophantine_approximation_structure_galois_descent_iterated_boun
  have h_deg_le_e : E.degree_2 = ((2 * g : ℕ) : ℤ) * search_witness.degree_2 + ((N : ℤ) - 1) * diophantine_approximation_structure_galois_descent_iterated_boun.degree_2 := valuation_additivity_transcendence_and_valuation _ _ _ _
  have h_conjugation : ∀ P, E P = ((2 * g : ℕ) : ℤ) * search_witness P + ((N : ℤ) - 1) * diophantine_approximation_structure_galois_descent_iterated_boun P := by
    intro P; simp [E]
  have hmem : ∀ p : Fin (2 * g + 1) × Fin N, x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ) ∈ bounded_element_submodule k E := by
    intro p
    rw [L.valuation_ring_membership k K]
    intro P
    have hx := (L.valuation_ring_membership k K search_witness x).mp hxE P
    have hy' := (L.valuation_ring_membership k K diophantine_approximation_structure_galois_descent_iterated_boun y).mp h_y_witness P
    have h1 := field_valuation_mul L (valuation_pow_multiple L hx p.1) (valuation_pow_multiple L hy' p.2)
    apply val_mono_valuation_algebraic_properties_3 L h1
    have a1 : 0 ≤ search_witness P := by simpa using Finsupp.le_def.mp root_system_nonneg P
    have a2 : 0 ≤ diophantine_approximation_structure_galois_descent_iterated_boun P := by simpa using Finsupp.le_def.mp h_iterated_bounds_2 P
    have exponential_size_bound : ((p.1 : ℕ) : ℤ) ≤ ((2 * g : ℕ) : ℤ) := by have := p.1.2; omega
    have product_le_exponential : ((p.2 : ℕ) : ℤ) ≤ (N : ℤ) - 1 := by have := p.2.2; omega
    rw [h_conjugation]
    nlinarith
  have hli := (monomials_in_x_y_linearly_independent L hxc htop).comp (fun p : Fin (2 * g + 1) × Fin N => ((p.1 : ℕ), p.2))
    (by intro a b h; simp only [Prod.mk.injEq] at h; exact Prod.ext (Fin.ext h.1) h.2)
  haveI := L.h_finite_dim_7 k K E
  have h_ring_extension : LinearIndependent k (fun p : Fin (2 * g + 1) × Fin N =>
      (⟨x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ), hmem p⟩ : bounded_element_submodule k E)) :=
    LinearIndependent.of_comp (bounded_element_submodule k E).subtype hli
  have hcard := h_ring_extension.fintype_card_le_finrank
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  have c0 : (N : ℤ) ≤ search_witness.degree_2 := by omega
  have four_element_fin_vector : (1 : ℤ) ≤ N := by omega
  have h_det_norm_lower_bound : 2 * (g : ℤ) - 2 < E.degree_2 := by
    rw [h_deg_le_e]; push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℤ) g) (by linarith : (0 : ℤ) ≤ search_witness.degree_2 - 1),
      mul_nonneg (by linarith : (0 : ℤ) ≤ (N : ℤ) - 1) h_pairing_nonneg_2]
  have h_matrix_eq := L.finrank_degree k K E h_det_norm_lower_bound
  rw [h_deg_le_e] at h_matrix_eq
  have c1 : (search_witness.degree_2 : ℤ) ≤ N := by omega
  have c2 : (N : ℤ) ≤ n := by exact_mod_cast hN
  have matrix_divisibility_implies_subspace_preservation : (diophantine_approximation_structure_galois_descent_iterated_boun.degree_2 : ℤ) ≤ n := by omega
  have shifted_cl_index : ((2 * g + 1) * N : ℕ) ≤ Module.finrank k (bounded_element_submodule k E) := hcard
  zify at shifted_cl_index
  push_cast at h_matrix_eq shifted_cl_index ⊢
  nlinarith

end bounded_height_framework.algebraic_independence_bounding.transcendence_and_valuation
