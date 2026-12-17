module
public import Proofs.affine_cover_coefficients
public import Proofs.linear_independent_powers_transcendence
public import Proofs.transcendence_basis_finite

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.transcendence_basis_filtration_degree
open bounded_height_framework.distance_completeness bounded_height_framework.distance_completeness.proper_integral_group_object_etale_derivations_galois_spectrum bounded_height_framework.V Module

variable {k : Type} [Field k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k}

variable [NumberField k]

theorem transcendental_not_polynomial_growth (hP : linear_independence_bound_valuation_wronskian_derivation_main) (hE : variety_covering_property) (hD : dual_basis_prop) (hC : valuation_subring_point_existence)
    (A : V.divisor_data) {y : V.K} (hy : Transcendental (fraction_field_of_filtration A) y) : ¬ A.polynomial_growth_condition_kahler_form_growth_conditions := by
  rintro ⟨c, hc, delta_neighborhood⟩
  obtain ⟨q, s, 𝒜, -, q_exists⟩ := hE k V Unit fun _ => A
  choose a ha using q_exists ()
  obtain ⟨C, range_bdd_above⟩ := hP k V.K (Fin (q + 1) ⊕ Unit) V.dim 𝒜.τ
    (Sum.elim (fun i => (a i)⁻¹) fun _ : Unit => y)
    (is_transcendence_basis_transcendence_basis_filtration_degree hD 𝒜) (gen_is_finite_gen 𝒜)
  set n := V.dim
  obtain ⟨m, h_house_bound_m, hmM⟩ :=
    (delta_neighborhood.and_eventually (Filter.eventually_ge_atTop (⌈(C : ℝ) * 3 ^ n / c⌉₊ + 1))).exists
  rw [degree_submodule_is_span] at h_house_bound_m
  have hm : 0 < m := by omega
  have h_abs_m_eq : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : (0 : ℝ) < c * (m : ℝ) ^ n := by positivity
  have hfin : 0 < finrank k (degree_submodule A m) := by exact_mod_cast hpos.trans_le h_house_bound_m
  have := Module.finite_of_finrank_pos hfin
  set h := finrank k (degree_submodule A m)
  let f : Fin h → V.K := fun i => (Module.finBasis k (degree_submodule A m) i : V.K)
  have hf : LinearIndependent k f :=
    (Module.finBasis k (degree_submodule A m)).linearIndependent.map' (degree_submodule A m).subtype
      (Submodule.ker_subtype _)
  have hs : ∀ i, A.periodic_function_structure m (f i) := fun i => (Module.finBasis k (degree_submodule A m) i).2
  have hind := linear_independent_powers_times_basis_transcendence_basis_filtration_degree A hm f hf hs hy
  have hbound := range_bdd_above (2 * m) ((m + 1) * h)
    ((fun p : Fin (m + 1) × Fin h => y ^ (p.1 : ℕ) * f p.2) ∘ finProdFinEquiv.symm)
    (hind.comp _ finProdFinEquiv.symm.injective)
    fun j => multiplicative_bound_composition A hC 𝒜.U 𝒜.covers a ha y
      (Nat.lt_succ_iff.mp (finProdFinEquiv.symm j).1.2) (hs _)
  have hbound_scaled : ((m : ℝ) + 1) * h ≤ C * (2 * m + 1) ^ n := by exact_mod_cast hbound
  have h3 : ((2 : ℝ) * m + 1) ^ n ≤ 3 ^ n * (m : ℝ) ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) n
  have hmn : (0 : ℝ) < (m : ℝ) ^ n := by positivity
  have key : c * ((m : ℝ) + 1) ≤ C * 3 ^ n := by
    have h1 : c * (m : ℝ) ^ n * ((m : ℝ) + 1) ≤ (C * 3 ^ n) * (m : ℝ) ^ n := by
      calc c * (m : ℝ) ^ n * ((m : ℝ) + 1) ≤ (h : ℝ) * ((m : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right h_house_bound_m (by positivity)
        _ = ((m : ℝ) + 1) * h := mul_comm _ _
        _ ≤ C * (2 * m + 1) ^ n := hbound_scaled
        _ ≤ C * (3 ^ n * (m : ℝ) ^ n) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (C * 3 ^ n) * (m : ℝ) ^ n := by ring
    nlinarith
  have hceil : (C : ℝ) * 3 ^ n / c < m := by
    have := Nat.le_ceil ((C : ℝ) * 3 ^ n / c)
    have hM : ((⌈(C : ℝ) * 3 ^ n / c⌉₊ + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hmM
    push_cast at hM
    linarith
  rw [div_lt_iff₀ hc] at hceil
  nlinarith

end bounded_height_framework.distance_completeness.transcendence_basis_filtration_degree
