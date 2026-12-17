import Proofs.frame_derivative_root
import Proofs.principal_divisor_class

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical TensorProduct

namespace prime_lift_and_divisor_transfer

variable {k F k' F' : Type} [Field k] [Field F] [Field k'] [Field F'] [Algebra k F]
  [Algebra k' F'] [Algebra F F']

private noncomputable def prime_lift_unique_preimage
    (h : ∀ P : valuation_subring_data_reduced_basis_valuation k F, ∃! P' : valuation_subring_data_reduced_basis_valuation k' F', P'.R.comap (algebraMap F F') = P.R)
    (P : valuation_subring_data_reduced_basis_valuation k F) : valuation_subring_data_reduced_basis_valuation k' F' :=
  (h P).exists.choose

variable (h : ∀ P : valuation_subring_data_reduced_basis_valuation k F, ∃! P' : valuation_subring_data_reduced_basis_valuation k' F', P'.R.comap (algebraMap F F') = P.R)

private theorem prime_lift_comap_spec (P : valuation_subring_data_reduced_basis_valuation k F) :
    (prime_lift_unique_preimage h P).R.comap (algebraMap F F') = P.R :=
  (h P).exists.choose_spec

private theorem prime_lift_uniqueness {P : valuation_subring_data_reduced_basis_valuation k F} {P' : valuation_subring_data_reduced_basis_valuation k' F'}
    (hP : P'.R.comap (algebraMap F F') = P.R) : P' = prime_lift_unique_preimage h P :=
  (h P).unique hP (prime_lift_comap_spec h P)

private theorem prime_lift_injective [alg_closed_char_zero_with_transcendental_ext k F] : Function.Injective (prime_lift_unique_preimage h) := by
  intro P Q hPQ
  apply valuation_subring_data_reduced_basis_valuation.divisor_eq_of_same_radical
  rw [← prime_lift_comap_spec h P, ← prime_lift_comap_spec h Q, hPQ]

private noncomputable def divisor_map_domain_lift (E : divisor_data k F) : divisor_data k' F' :=
  E.mapDomain (prime_lift_unique_preimage h)

private theorem divisor_lift_eval_on_lifted_prime [alg_closed_char_zero_with_transcendental_ext k F] (E : divisor_data k F) (P : valuation_subring_data_reduced_basis_valuation k F) :
    divisor_map_domain_lift h E (prime_lift_unique_preimage h P) = E P :=
  Finsupp.mapDomain_apply_of_injective (prime_lift_injective h) E P

private theorem divisor_lift_vanishes_unmatched (E : divisor_data k F) {P' : valuation_subring_data_reduced_basis_valuation k' F'}
    (hP' : ∀ P : valuation_subring_data_reduced_basis_valuation k F, P'.R.comap (algebraMap F F') ≠ P.R) : divisor_map_domain_lift h E P' = 0 := by
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨P, rfl⟩
  exact hP' P (prime_lift_comap_spec h P)

private theorem divisor_lift_uniqueness [alg_closed_char_zero_with_transcendental_ext k F] (E : divisor_data k F) (E' : divisor_data k' F')
    (h1 : ∀ (P : valuation_subring_data_reduced_basis_valuation k F) (P' : valuation_subring_data_reduced_basis_valuation k' F'), P'.R.comap (algebraMap F F') = P.R → E' P' = E P)
    (h2 : ∀ P' : valuation_subring_data_reduced_basis_valuation k' F', (∀ P : valuation_subring_data_reduced_basis_valuation k F, P'.R.comap (algebraMap F F') ≠ P.R) →
      E' P' = 0) :
    E' = divisor_map_domain_lift h E := by
  ext P'
  by_cases hex : ∃ P : valuation_subring_data_reduced_basis_valuation k F, P'.R.comap (algebraMap F F') = P.R
  · obtain ⟨P, hP⟩ := hex
    rw [h1 P P' hP, prime_lift_uniqueness h hP, divisor_lift_eval_on_lifted_prime]
  · simp only [not_exists] at hex
    rw [h2 P' hex, divisor_lift_vanishes_unmatched h E hex]

private theorem divisor_lift_degree_preserved (E : divisor_data k F) : (divisor_map_domain_lift h E).degree_2 = E.degree_2 := by
  unfold divisor_map_domain_lift divisor_data.degree_2
  exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)

private theorem divisor_lift_add_single (E : divisor_data k F) (P : valuation_subring_data_reduced_basis_valuation k F) (n : ℤ) :
    divisor_map_domain_lift h (E + Finsupp.single P n) = divisor_map_domain_lift h E + Finsupp.single (prime_lift_unique_preimage h P) n := by
  unfold divisor_map_domain_lift
  rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single]

private theorem witt_vector_single_valuation (P : valuation_subring_data_reduced_basis_valuation k F) (n : ℤ) :
    divisor_data.degree_2 (Finsupp.single P n : divisor_data k F) = n := by
  unfold divisor_data.degree_2
  exact Finsupp.sum_single_index rfl

private theorem derivation_nonneg {D : divisor_data k F} (hD : 0 ≤ D) : 0 ≤ D.degree_2 :=
  Finsupp.sum_nonneg fun P _ => hD P

variable [Algebra k k'] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F']
  [alg_closed_char_zero_with_transcendental_ext k F] [alg_closed_char_zero_with_transcendental_ext k' F']

private theorem prime_lift_minpoly_compat (hPl : place_correspondence) (hR : valuation_ring_characterization_reduced_basis_valuation) (hc : linearly_disjoint_extension k F k' F')
    {P : valuation_subring_data_reduced_basis_valuation k F} {P' : valuation_subring_data_reduced_basis_valuation k' F'} (hP : P'.R.comap (algebraMap F F') = P.R) (f : F) :
    P'.to_fin_conversion (algebraMap F F' f) = P.to_fin_conversion f := by
  rcases (hPl k F k' F' ‹_› ‹_› hc).1 P' with ⟨Q, hQ, add_order_eq_n⟩ | hreg
  · have hQP : Q = P := valuation_subring_data_reduced_basis_valuation.divisor_eq_of_same_radical (hQ.symm.trans hP)
    subst hQP
    exact add_order_eq_n f
  · exfalso
    apply P.ne_top
    rw [eq_top_iff]
    intro a _
    rw [← hP, ValuationSubring.mem_comap]
    exact (hR k' F' P' _).2 (hreg a)

private theorem valuation_comap_equiv (hPl : place_correspondence) (hR : valuation_ring_characterization_reduced_basis_valuation) (hc : linearly_disjoint_extension k F k' F')
    {P : valuation_subring_data_reduced_basis_valuation k F} {P' : valuation_subring_data_reduced_basis_valuation k' F'} (hP : P'.R.comap (algebraMap F F') = P.R) (n : ℤ)
    (f : F) : P'.upper_tail_sup n (algebraMap F F' f) ↔ P.upper_tail_sup n f := by
  unfold valuation_subring_data_reduced_basis_valuation.upper_tail_sup
  rw [prime_lift_minpoly_compat hPl hR hc hP f, map_eq_zero_iff _ (algebraMap F F').injective]

private theorem valuation_zero_on_non_matching (hPl : place_correspondence) (hc : linearly_disjoint_extension k F k' F')
    {P' : valuation_subring_data_reduced_basis_valuation k' F'} (hP' : ∀ P : valuation_subring_data_reduced_basis_valuation k F, P'.R.comap (algebraMap F F') ≠ P.R) (f : F) :
    P'.upper_tail_sup 0 (algebraMap F F' f) := by
  rcases (hPl k F k' F' ‹_› ‹_› hc).1 P' with ⟨Q, hQ, _⟩ | hreg
  · exact absurd hQ (hP' Q)
  · exact hreg f

private theorem mem_ker_iff_base (hPl : place_correspondence) (hR : valuation_ring_characterization_reduced_basis_valuation) (hc : linearly_disjoint_extension k F k' F')
    (hI : valuation_ring_membership_char) (E : divisor_data k F) (f : F) :
    algebraMap F F' f ∈ bounded_element_submodule k' (divisor_map_domain_lift h E) ↔ f ∈ bounded_element_submodule k E := by
  rw [hI k' F', hI k F]
  constructor
  · intro hf P
    have hP := hf (prime_lift_unique_preimage h P)
    rwa [divisor_lift_eval_on_lifted_prime, valuation_comap_equiv hPl hR hc (prime_lift_comap_spec h P)] at hP
  · intro hf P'
    by_cases hex : ∃ P : valuation_subring_data_reduced_basis_valuation k F, P'.R.comap (algebraMap F F') = P.R
    · obtain ⟨P, hP⟩ := hex
      rw [prime_lift_uniqueness h hP, divisor_lift_eval_on_lifted_prime,
        valuation_comap_equiv hPl hR hc (prime_lift_comap_spec h P)]
      exact hf P
    · simp only [not_exists] at hex
      rw [divisor_lift_vanishes_unmatched h E hex, neg_zero]
      exact valuation_zero_on_non_matching hPl hc hex f


private theorem ideal_finrank_bound (hPl : place_correspondence) (hR : valuation_ring_characterization_reduced_basis_valuation) (hc : linearly_disjoint_extension k F k' F')
    (hI : valuation_ring_membership_char) (evaluate_at_onepoint : valuation_ring_finite_dimensional) (E : divisor_data k F) :
    Module.finrank k (bounded_element_submodule k E) ≤ Module.finrank k' (bounded_element_submodule k' (divisor_map_domain_lift h E)) := by
  have := evaluate_at_onepoint k F E
  have := evaluate_at_onepoint k' F' (divisor_map_domain_lift h E)
  let φ : k' ⊗[k] F →ₐ[k'] F' :=
    Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId k' F') (IsScalarTower.toAlgHom k F F')
  have hφ : Function.Injective φ := by
    have heq : ∀ x, φ x = Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k k' F')
        (IsScalarTower.toAlgHom k F F') x := by
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul a b => simp [φ]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    intro x y hxy
    apply hc.2
    rw [← heq, ← heq, hxy]
  let ψ : k' ⊗[k] bounded_element_submodule k E →ₗ[k'] F' := φ.toLinearMap ∘ₗ (bounded_element_submodule k E).subtype.baseChange k'
  have hψ : Function.Injective ψ := by
    apply hφ.comp
    rw [LinearMap.baseChange_eq_ltensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  have hrange : ∀ x, ψ x ∈ bounded_element_submodule k' (divisor_map_domain_lift h E) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      have hb : algebraMap F F' b ∈ bounded_element_submodule k' (divisor_map_domain_lift h E) :=
        (mem_ker_iff_base h hPl hR hc hI E b).2 b.2
      have hab := (bounded_element_submodule k' (divisor_map_domain_lift h E)).smul_mem a hb
      simpa [ψ, φ, Algebra.smul_def] using hab
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  have hle := LinearMap.finrank_le_finrank_of_injective
    (f := LinearMap.codRestrict (bounded_element_submodule k' (divisor_map_domain_lift h E)) ψ hrange)
    (fun x y hxy => hψ (congrArg Subtype.val hxy))
  rwa [Module.finrank_baseChange] at hle

private theorem kernel_rank_increment_inequality (hPl : place_correspondence) (hR : valuation_ring_characterization_reduced_basis_valuation)
    (hc : linearly_disjoint_extension k F k' F') (hI : valuation_ring_membership_char) (evaluate_at_onepoint : valuation_ring_finite_dimensional) (hS : divisor_rank_inequality) (E : divisor_data k F)
    (P : valuation_subring_data_reduced_basis_valuation k F) :
    (Module.finrank k (bounded_element_submodule k (E + Finsupp.single P 1)) : ℤ) - Module.finrank k (bounded_element_submodule k E) ≤
      (Module.finrank k' (bounded_element_submodule k' (divisor_map_domain_lift h (E + Finsupp.single P 1))) : ℤ) -
        Module.finrank k' (bounded_element_submodule k' (divisor_map_domain_lift h E)) := by
  have := evaluate_at_onepoint k F (E + Finsupp.single P 1)
  have := evaluate_at_onepoint k' F' (divisor_map_domain_lift h (E + Finsupp.single P 1))
  have hle : E ≤ E + Finsupp.single P 1 :=
    le_add_of_nonneg_right (Finsupp.single_nonneg.2 zero_le_one)
  have hle' : divisor_map_domain_lift h E ≤ divisor_map_domain_lift h (E + Finsupp.single P 1) := by
    rw [divisor_lift_add_single]
    exact le_add_of_nonneg_right (Finsupp.single_nonneg.2 zero_le_one)
  have reduce_polynomial_identity_to_S := hS k F E _ hle
  rw [add_sub_cancel_left, witt_vector_single_valuation] at reduce_polynomial_identity_to_S
  have h_finrank_mono := Submodule.finrank_mono (frame_rank_monotone hI hle')
  by_cases hlt : bounded_element_submodule k E < bounded_element_submodule k (E + Finsupp.single P 1)
  · obtain ⟨f, hf, hfE⟩ := SetLike.exists_of_lt hlt
    have hlt' : bounded_element_submodule k' (divisor_map_domain_lift h E) < bounded_element_submodule k' (divisor_map_domain_lift h (E + Finsupp.single P 1)) :=
      SetLike.lt_iff_le_and_exists.2 ⟨frame_rank_monotone hI hle', algebraMap F F' f,
        (mem_ker_iff_base h hPl hR hc hI _ f).2 hf,
        fun hf' => hfE ((mem_ker_iff_base h hPl hR hc hI _ f).1 hf')⟩
    have := Submodule.finrank_lt_finrank_of_lt hlt'
    omega
  · have heq : bounded_element_submodule k E = bounded_element_submodule k (E + Finsupp.single P 1) :=
      eq_of_le_of_not_lt (frame_rank_monotone hI hle) hlt
    rw [← heq]
    omega

private theorem transcendence_degree_le (hPl : place_correspondence) (hR : valuation_ring_characterization_reduced_basis_valuation) (hc : linearly_disjoint_extension k F k' F')
    (hD : derivation_extension_reduced_basis_valuation) (hK : frame_K_formula) (hO : derivation_scaling_by_unit_value) (hM : valuation_multiplicative_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation)
    (hP : valuation_surjective_reduced_basis_valuation)
    (hE : exists_derivation_unit_value) (hX : derivation_coefficient_formula_reduced_basis_valuation) (total_coeff_degree : frame_canonical_rank_formula) :
    genus_2 k F ≤ genus_2 k' F' := by
  have h := (hPl k F k' F' ‹_› ‹_› hc).2
  obtain ⟨x, hxt, -⟩ := (‹alg_closed_char_zero_with_transcendental_ext k F›).finite_type_integral_finitely_generated
  have hxc : ∀ c : k, x ≠ algebraMap k F c := fun c hx =>
    hxt (by rw [hx]; exact isAlgebraic_algebraMap c)
  obtain ⟨D, rep_zero_witness⟩ := hE k F x hxc
  obtain ⟨D', hD'⟩ := (hD k F k' F' ‹_› ‹_› hc).1 D
  let Φ : Frame k F := ⟨x, D, rep_zero_witness⟩
  let Φ' : Frame k' F' := ⟨algebraMap F F' x, D', by rw [hD', rep_zero_witness, map_one]⟩
  have hK1 : ∀ P : valuation_subring_data_reduced_basis_valuation k F, Φ'.K (prime_lift_unique_preimage h P) = Φ.K P := by
    intro P
    obtain ⟨z, hz⟩ := hP k F P
    have hz' : (prime_lift_unique_preimage h P).to_fin_conversion (algebraMap F F' z) = 1 := by
      rw [prime_lift_minpoly_compat hPl hR hc (prime_lift_comap_spec h P)]
      exact hz
    rw [hK k' F' Φ' _ _ hz', hK k F Φ P z hz]
    change -((prime_lift_unique_preimage h P).to_fin_conversion (D' (algebraMap F F' z))) = -(P.to_fin_conversion (D z))
    rw [hD', prime_lift_minpoly_compat hPl hR hc (prime_lift_comap_spec h P)]
  have hK2 : ∀ P' : valuation_subring_data_reduced_basis_valuation k' F', (∀ P : valuation_subring_data_reduced_basis_valuation k F, P'.R.comap (algebraMap F F') ≠ P.R) →
      0 ≤ Φ'.K P' := by
    intro P' hP'
    obtain ⟨t, ht⟩ := hP k' F' P'
    have htc : ∀ c : k', t ≠ algebraMap k' F' c := by
      intro c htc
      by_cases hc0 : c = 0
      · rw [htc, hc0, map_zero, valuation_subring_data_reduced_basis_valuation.valuation_alt_zero_maps_to_zero] at ht
        exact absurd ht (by norm_num)
      · rw [htc, hC k' F' P' c hc0] at ht
        exact absurd ht (by norm_num)
    obtain ⟨approximation_admissibility, h_diff_det⟩ := hE k' F' t htc
    have hx1 : D' t * approximation_admissibility (algebraMap F F' x) = 1 := by
      have h1 := congrArg (fun δ : Derivation k' F' F' => δ (algebraMap F F' x))
        (hO k' F' approximation_admissibility D' t h_diff_det)
      simp only [Derivation.smul_apply, smul_eq_mul] at h1
      rw [← h1]
      exact Φ'.hD
    have hreg : approximation_admissibility (algebraMap F F' x) ∈ P'.R := by
      have hX' := (hX k' F' P' t (approximation_admissibility.restrictScalars ℤ) 0 ht (by intro c; simp)).1
      have cubic_diophantine_bound_for_helper_fn := hX'.2 (by simp [h_diff_det])
      exact cubic_diophantine_bound_for_helper_fn _ ((hR k' F' P' _).2 (valuation_zero_on_non_matching hPl hc hP' x))
    have kernel_nonzero : approximation_admissibility (algebraMap F F' x) ≠ 0 := right_ne_zero_of_mul_eq_one hx1
    have add_order_eq_n := hM k' F' P' _ _ (left_ne_zero_of_mul_eq_one hx1) kernel_nonzero
    rw [hx1, valuation_subring_data_reduced_basis_valuation.height_one_valuation_one P' hM] at add_order_eq_n
    rcases (hR k' F' P' _).1 hreg with h0 | h0
    · exact absurd h0 kernel_nonzero
    rw [hK k' F' Φ' P' t ht]
    change 0 ≤ -P'.to_fin_conversion (D' t)
    omega
  have hdiff : 0 ≤ Φ'.K - divisor_map_domain_lift h Φ.K := by
    intro P'
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_sub, Pi.sub_apply, sub_nonneg]
    by_cases hex : ∃ P : valuation_subring_data_reduced_basis_valuation k F, P'.R.comap (algebraMap F F') = P.R
    · obtain ⟨P, hP⟩ := hex
      rw [prime_lift_uniqueness h hP, divisor_lift_eval_on_lifted_prime, hK1]
    · simp only [not_exists] at hex
      rw [divisor_lift_vanishes_unmatched h _ hex]
      exact hK2 P' hex
  have h_deg_eq := derivation_nonneg hdiff
  rw [divisor_data.degree_sub, divisor_lift_degree_preserved, total_coeff_degree k F Φ, total_coeff_degree k' F' Φ'] at h_deg_eq
  omega

end prime_lift_and_divisor_transfer

open prime_lift_and_divisor_transfer in
theorem main_theorem_implication_chain_reduced_basis_valuation : derivation_extension_reduced_basis_valuation → frame_K_formula → derivation_scaling_by_unit_value → valuation_ring_characterization_reduced_basis_valuation → valuation_multiplicative_reduced_basis_valuation → valuation_additive_reduced_basis_valuation → valuation_trivial_on_base_reduced_basis_valuation → valuation_surjective_reduced_basis_valuation → valuation_residue_approximation → infinitely_many_valuations → frame_support_finiteness → coefficient_nonvanishing_at_order → derivation_coefficient_formula_reduced_basis_valuation → uniformizer_embedding_laurent → implication_chain_a_reduced_basis_valuation := by
  intro hD hK hO hR hM _ hC hP _ limit_of_frobenius_twists _ _ hX _ hPl hI evaluate_at_onepoint _ total_coeff_degree log_ratio_nonneg hS hE k F k' F'
    _ _ _ _ _ _ _ _ _ _ _ hF hF' hc E E' h1 h2
  have h := (hPl k F k' F' hF hF' hc).2
  rw [divisor_lift_uniqueness h E E' h1 h2]
  have hg := transcendence_degree_le hPl hR hc hD hK hO hM hC hP hE hX total_coeff_degree
  have : Nonempty (valuation_subring_data_reduced_basis_valuation k F) := (limit_of_frobenius_twists k F).nonempty
  obtain ⟨P₀⟩ := this
  have bound_monotone_exponent : ∀ n : ℕ,
      (Module.finrank k' (bounded_element_submodule k' (divisor_map_domain_lift h E)) : ℤ) - Module.finrank k (bounded_element_submodule k E) ≤
        (Module.finrank k' (bounded_element_submodule k' (divisor_map_domain_lift h (E + Finsupp.single P₀ (n : ℤ)))) : ℤ) -
          Module.finrank k (bounded_element_submodule k (E + Finsupp.single P₀ (n : ℤ))) := by
    intro n
    induction n with
    | zero => rw [Nat.cast_zero, Finsupp.single_zero, add_zero]
    | succ n ih =>
      have hsplit : E + Finsupp.single P₀ ((n + 1 : ℕ) : ℤ) =
          (E + Finsupp.single P₀ (n : ℤ)) + Finsupp.single P₀ 1 := by
        rw [add_assoc, ← Finsupp.single_add]
        push_cast
        rfl
      have reduce_polynomial_identity_to_S := kernel_rank_increment_inequality h hPl hR hc hI evaluate_at_onepoint hS
        (E + Finsupp.single P₀ (n : ℤ)) P₀
      rw [hsplit]
      omega
  set n : ℕ := 2 * genus_2 k F + 2 * genus_2 k' F' + E.degree_2.natAbs with hn
  set B := E + Finsupp.single P₀ (n : ℤ) with hB
  have pairing_eq_n : B.degree_2 = E.degree_2 + n := by rw [hB, divisor_data.add_is_additive, witt_vector_single_valuation]
  have h_vanishing_graded : 2 * (genus_2 k F : ℤ) - 2 < B.degree_2 := by omega
  have not_ideal_mem : 2 * (genus_2 k' F' : ℤ) - 2 < (divisor_map_domain_lift h B).degree_2 := by
    rw [divisor_lift_degree_preserved]
    omega
  have hB1 := log_ratio_nonneg k F B h_vanishing_graded
  have etale_lifting_3 := log_ratio_nonneg k' F' (divisor_map_domain_lift h B) not_ideal_mem
  rw [divisor_lift_degree_preserved] at etale_lifting_3
  have h_e_eq_zero := ideal_finrank_bound h hPl hR hc hI evaluate_at_onepoint E
  have h_sym := bound_monotone_exponent n
  rw [← hB] at h_sym
  omega

end bounded_height_framework.reduced_basis_valuation
