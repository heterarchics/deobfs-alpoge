import Proofs.frame_approximation_bounds
import Proofs.frame_derivative_root
import Proofs.lattice_reduction_scheme
import Proofs.lattice_adele_bound
import Proofs.valuation_vanishing_coefficients

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_arithmetic_geometry_results

open Module reduced_basis_valuation

namespace power_condition

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def independent_pair_structure (V : Submodule k F) (D : divisor_data k F) : Prop :=
  V ≤ bounded_element_submodule k D ∧ ∀ P : valuation_subring_data_reduced_basis_valuation k F, ∃ s ∈ V, s ≠ 0 ∧ P.to_fin_conversion s + D P = 0

theorem single_sub_le (A : divisor_data k F) (P : valuation_subring_data_reduced_basis_valuation k F) : A - Finsupp.single P 1 ≤ A :=
  sub_le_self _ (Finsupp.single_nonneg.mpr zero_le_one)

variable [alg_closed_char_zero_with_transcendental_ext k F]

theorem single_sub_degree (A : divisor_data k F) (P : valuation_subring_data_reduced_basis_valuation k F) : divisor_data.degree_2 (A - Finsupp.single P 1) = A.degree_2 - 1 := by
  rw [divisor_data.degree_sub]
  congr 1
  exact Finsupp.sum_single_index rfl

theorem degree_monotone_subspace {A B : divisor_data k F} (h : A ≤ B) : A.degree_2 ≤ B.degree_2 := by
  have : 0 ≤ divisor_data.degree_2 (B - A) := Finset.sum_nonneg fun P _ => Finsupp.le_def.mp (sub_nonneg.mpr h) P
  rw [divisor_data.degree_sub] at this
  omega

variable (cl : conjecture_bundle_reduced_basis_valuation)
include cl

theorem derivation_nonneg {A : divisor_data k F} (h : bounded_element_submodule k A ≠ ⊥) : 0 ≤ A.degree_2 :=
  not_lt.mp fun h' => h (cl.neg_degree_trivial k F A h')

theorem kernel_single_sub_char {A : divisor_data k F} {P : valuation_subring_data_reduced_basis_valuation k F} {s : F} (h : s ∈ bounded_element_submodule k A) :
    s ∉ bounded_element_submodule k (A - Finsupp.single P 1) ↔ s ≠ 0 ∧ P.to_fin_conversion s + A P = 0 := by
  classical
  rw [cl.valuation_ring_membership] at h ⊢
  constructor
  · intro hn
    obtain ⟨Q, hQ⟩ := not_forall.mp hn
    have s0 : s ≠ 0 := fun e => hQ (.inl e)
    have h1 := (Q.iff_le_valuation s0).mp (h Q)
    rw [Q.iff_le_valuation s0, Finsupp.sub_apply, Finsupp.single_apply] at hQ
    split_ifs at hQ with e
    · subst e
      exact ⟨s0, by omega⟩
    · omega
  · rintro ⟨s0, e⟩ hn
    have := (P.iff_le_valuation s0).mp (hn P)
    rw [Finsupp.sub_apply, Finsupp.single_eq_same] at this
    omega

theorem exists_adapted_derivation {V : Submodule k F} (hV : V ≠ ⊥) {A : divisor_data k F} (h : V ≤ bounded_element_submodule k A) : ∃ D ≤ A, independent_pair_structure V D := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, A.degree_2 < n := ⟨A.degree_2.toNat + 1, by omega⟩
  induction n generalizing A with
  | zero => exact absurd (derivation_nonneg cl (ne_bot_of_le_ne_bot hV h)) (by omega)
  | succ n ih =>
    by_cases hP : ∃ P, V ≤ bounded_element_submodule k (A - Finsupp.single P 1)
    · obtain ⟨P, hP⟩ := hP
      obtain ⟨D, h1, h2⟩ := ih hP (by rw [single_sub_degree]; omega)
      exact ⟨D, h1.trans (single_sub_le A P), h2⟩
    · refine ⟨A, le_rfl, h, fun P => ?_⟩
      obtain ⟨s, s1, s2⟩ := SetLike.not_le_iff_exists.mp (not_exists.mp hP P)
      exact ⟨s, s1, (kernel_single_sub_char cl (h s1)).mp s2⟩

theorem kernel_finrank_monotone_derivation_kernel_and_adapted_submodules {A B : divisor_data k F} (h : A ≤ B) : finrank k (bounded_element_submodule k A) ≤ finrank k (bounded_element_submodule k B) :=
  have := cl.h_finite_dim_7 k F B
  Submodule.finrank_mono (frame_rank_monotone cl.valuation_ring_membership h)

theorem kernel_nontrivial_iff_pos_finrank {A : divisor_data k F} : bounded_element_submodule k A ≠ ⊥ ↔ 0 < finrank k (bounded_element_submodule k A) := by
  have := cl.h_finite_dim_7 k F A
  rw [Nat.pos_iff_ne_zero, Ne, Ne, Submodule.finrank_eq_zero]

theorem kernel_single_sub_finrank_drop_iff {A : divisor_data k F} {P : valuation_subring_data_reduced_basis_valuation k F} : finrank k (bounded_element_submodule k (A - Finsupp.single P 1)) < finrank k (bounded_element_submodule k A) ↔
    ∃ s ∈ bounded_element_submodule k A, s ≠ 0 ∧ P.to_fin_conversion s + A P = 0 := by
  have := cl.h_finite_dim_7 k F A
  have := cl.h_finite_dim_7 k F (A - Finsupp.single P 1)
  constructor
  · intro h
    obtain ⟨s, s1, s2⟩ := SetLike.not_le_iff_exists.mp fun h' => h.not_ge (Submodule.finrank_mono h')
    exact ⟨s, s1, (kernel_single_sub_char cl s1).mp s2⟩
  · rintro ⟨s, s1, s2⟩
    exact Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne (frame_rank_monotone cl.valuation_ring_membership (single_sub_le A P)) fun e => (kernel_single_sub_char cl s1).mpr s2 (e ▸ s1))

variable (X : Frame k F)
include X

theorem product_in_squared_level {A B : divisor_data k F} {s t : F} (hs : s ∈ bounded_element_submodule k A) (ht : t ∈ bounded_element_submodule k B) : s * t ∈ bounded_element_submodule k (A + B) :=
  ((integral_closure_condition_integral_closure_valuation_correspondence.lattice_reduction_implies_extended_scheme cl k F X).2 A).2.1 B s hs t ht

theorem kernel_single_sub_finrank_bound (A : divisor_data k F) (P : valuation_subring_data_reduced_basis_valuation k F) :
    finrank k (bounded_element_submodule k A) ≤ finrank k (bounded_element_submodule k (A - Finsupp.single P 1)) + 1 := by
  have h1 := cl.linear_dim_growth k F X A
  have h2 := cl.linear_dim_growth k F X (A - Finsupp.single P 1)
  have h3 := kernel_finrank_monotone_derivation_kernel_and_adapted_submodules cl (sub_le_sub_left (single_sub_le A P) X.K)
  rw [single_sub_degree] at h2
  omega

theorem rank_quotient_additivity {A B : divisor_data k F} (hA : 0 < finrank k (bounded_element_submodule k A)) (hB : 0 < finrank k (bounded_element_submodule k B)) :
    finrank k (bounded_element_submodule k A) + finrank k (bounded_element_submodule k B) ≤ finrank k (bounded_element_submodule k (A + B)) + 1 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, A.degree_2 + B.degree_2 < n := ⟨(A.degree_2 + B.degree_2).toNat + 1, by omega⟩
  have := cl.infinitely_many_valuations_2 k F
  obtain ⟨P⟩ : Nonempty (valuation_subring_data_reduced_basis_valuation k F) := inferInstance
  induction n generalizing A B with
  | zero =>
    have := derivation_nonneg cl ((kernel_nontrivial_iff_pos_finrank cl).mpr hA)
    have := derivation_nonneg cl ((kernel_nontrivial_iff_pos_finrank cl).mpr hB)
    omega
  | succ n ih =>
    have a1 := fun h => ih (A := A - Finsupp.single P 1) h hB (by rw [single_sub_degree]; omega)
    have exponential_size_bound := fun h => ih (B := B - Finsupp.single P 1) hA h (by rw [single_sub_degree]; omega)
    rw [sub_add_eq_add_sub] at a1
    rw [← add_sub_assoc] at exponential_size_bound
    have a2 := kernel_single_sub_finrank_bound cl X A P
    have product_le_exponential := kernel_single_sub_finrank_bound cl X B P
    have c1 := kernel_finrank_monotone_derivation_kernel_and_adapted_submodules cl (single_sub_le (A + B) P)
    by_cases a3 : finrank k (bounded_element_submodule k (A - Finsupp.single P 1)) < finrank k (bounded_element_submodule k A)
    · by_cases card_le_two_pow_threshold : finrank k (bounded_element_submodule k (B - Finsupp.single P 1)) < finrank k (bounded_element_submodule k B)
      · obtain ⟨s, s1, s2, main_theorem_chain_2_main_implication_chains⟩ := (kernel_single_sub_finrank_drop_iff cl).mp a3
        obtain ⟨t, t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds⟩ := (kernel_single_sub_finrank_drop_iff cl).mp card_le_two_pow_threshold
        have c2 := (kernel_single_sub_finrank_drop_iff cl (A := A + B) (P := P)).mpr ⟨s * t, product_in_squared_level cl X s1 t1, mul_ne_zero s2 t2, by
          rw [cl.valuation_log_index_multiplicative_height_valuation_decompositio k F P s t s2 t2, Finsupp.add_apply]; omega⟩
        omega
      · omega
    · omega

omit X in
theorem beta_one_in_level_one {A : divisor_data k F} (h : 0 ≤ A) : 0 < finrank k (bounded_element_submodule k A) :=
  (kernel_nontrivial_iff_pos_finrank cl).mp ((Submodule.ne_bot_iff _).mpr
    ⟨_, frame_rank_monotone cl.valuation_ring_membership h (algebraMap_zero_in_valuation cl.valuation_ring_membership cl.trivial_on_base 1), by simp⟩)

theorem kernel_derivation_finrank_equals_genus : finrank k (bounded_element_submodule k X.K) = genus_2 k F := by
  have h1 := cl.linear_dim_growth k F X X.K
  have h2 := cl.rank_upper_bound_2 k F 0 le_rfl
  have h3 := beta_one_in_level_one cl (A := (0 : divisor_data k F)) le_rfl
  have h4 := cl.rank_formula_3 k F X
  rw [sub_self] at h1
  change _ ≤ (0 : ℤ) + 1 at h2
  omega

theorem divisor_degree_submodule_bound {V : Submodule k F} (hV : V ≠ ⊥) {D : divisor_data k F} (h : V ≤ bounded_element_submodule k D) (hD : D ≤ X.K) :
    2 * (finrank k V : ℤ) - 2 ≤ D.degree_2 := by
  have := cl.h_finite_dim_7 k F D
  have h0 := Submodule.finrank_mono h
  have h1 := rank_quotient_additivity cl X ((kernel_nontrivial_iff_pos_finrank cl).mp (ne_bot_of_le_ne_bot hV h)) (beta_one_in_level_one cl (sub_nonneg.mpr hD))
  have h2 := cl.linear_dim_growth k F X D
  rw [add_sub_cancel, kernel_derivation_finrank_equals_genus cl X] at h1
  omega

theorem independent_pair_structure.mul {V : Submodule k F} {D B : divisor_data k F} (h : independent_pair_structure V D)
    (hB : 2 * (genus_2 k F : ℤ) - 2 < B.degree_2 - D.degree_2) : V * bounded_element_submodule k B = bounded_element_submodule k (D + B) :=
  le_antisymm (Submodule.mul_le.mpr fun _ hs _ ht => product_in_squared_level cl X (h.1 hs) ht)
    (integral_closure_condition_integral_closure_valuation_correspondence.lattice_axioms_imply_adele_bound cl (integral_closure_condition_integral_closure_valuation_correspondence.lattice_reduction_implies_extended_scheme cl) k F X D B V h.1 h.2 (by rwa [divisor_data.degree_sub]))

theorem derivation_commutator_span {a a' : F} (h : a ∈ X.R 7 0) (h' : a' ∈ X.R 7 0) : a * X.D a' - a' * X.D a ∈ X.R 15 0 := by
  unfold Frame.R at *
  rw [cl.valuation_ring_membership] at h h' ⊢
  intro P
  obtain ⟨z, hz⟩ := cl.h_val_surjective k F P
  obtain ⟨z0, derivation_pair_in_closure⟩ := X.frame_derivative_and_K_identity cl.trivial_on_base cl.exists_derivation_unit cl.derivation_scaling_value cl.frame_k_formula P hz
  have e : ∀ g : F, (a * X.D a' - a' * X.D a) * g ^ 15 =
      a * g ^ 7 * (g * X.D (a' * g ^ 7)) - a' * g ^ 7 * (g * X.D (a * g ^ 7)) := fun g => by
    simp only [X.D.leibniz, smul_eq_mul]
    ring
  have r : ∀ c : F, P.upper_tail_sup (-((7 : ℤ) • X.K + 0) P) c → P.upper_tail_sup 0 (c * (X.D z)⁻¹ ^ 7) := fun c hc => by
    refine P.val_mono_valuation_algebraic_properties_3 ?_ (P.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio hc (.inr le_rfl))
    rw [P.valuation_nat_pow_scales cl.valuation_log_index_multiplicative_height_valuation_decompositio (inv_ne_zero z0), P.valuation_inv_negates cl.valuation_log_index_multiplicative_height_valuation_decompositio z0]
    simp [derivation_pair_in_closure]
  have d : ∀ c : F, P.upper_tail_sup 0 c → P.upper_tail_sup 0 ((X.D z)⁻¹ * X.D c) := fun c hc => by
    simpa using ((integral_closure_condition_integral_closure_valuation_correspondence.lattice_reduction_implies_valuation_shift cl k F X P z hz).2 c hc).1 1
  have w := P.val_sub_valuation_algebraic_properties_3 cl.valuation_log_index_multiplicative_height_valuation_decompositio cl.multiplicative_to_additive_valuation (P.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio (r a (h P)) (d _ (r a' (h' P))))
    (P.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio (r a' (h' P)) (d _ (r a (h P))))
  rw [← e] at w
  have w' := P.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio w (b := X.D z ^ 15) (.inr le_rfl)
  rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ z0, one_pow, mul_one, P.valuation_nat_pow_scales cl.valuation_log_index_multiplicative_height_valuation_decompositio z0] at w'
  refine P.val_mono_valuation_algebraic_properties_3 ?_ w'
  simp [derivation_pair_in_closure]

theorem wronskian_span_satisfies_condition (hg : 2 ≤ genus_2 k F) :
    independent_pair_structure (.span k {φ | ∃ a ∈ X.R 7 0, ∃ a' ∈ X.R 7 0, φ = a * X.D a' - a' * X.D a}) ((15 : ℤ) • X.K + 0) := by
  refine ⟨Submodule.span_le.mpr ?_, fun P => ?_⟩
  · rintro _ ⟨a, h, a', h', rfl⟩
    exact derivation_commutator_span cl X h h'
  have h_derivation_bound : divisor_data.degree_2 ((7 : ℤ) • X.K + 0) = 7 * (2 * genus_2 k F - 2) := by
    rw [add_zero, divisor_data.divisor_smul_coeff, cl.rank_formula_3]
  obtain ⟨a, h, a0, a1⟩ := ((integral_closure_condition_integral_closure_valuation_correspondence.lattice_reduction_implies_extended_scheme cl k F X).2 ((7 : ℤ) • X.K + 0)).2.2.2.2.1 (by omega) P
  obtain ⟨a', h', index_three, exponential_size_bound⟩ := ((integral_closure_condition_integral_closure_valuation_correspondence.lattice_reduction_implies_extended_scheme cl k F X).2 ((7 : ℤ) • X.K + 0 - Finsupp.single P 1)).2.2.2.2.1
    (by rw [single_sub_degree]; omega) P
  rw [Finsupp.sub_apply, Finsupp.single_eq_same] at exponential_size_bound
  obtain ⟨z0, derivation_pair_in_closure⟩ := X.frame_derivative_and_K_identity cl.trivial_on_base cl.exists_derivation_unit cl.derivation_scaling_value cl.frame_k_formula P (z := a' / a)
    (by rw [P.valuation_div_subtracts cl.valuation_log_index_multiplicative_height_valuation_decompositio index_three a0]; omega)
  have e : a * X.D a' - a' * X.D a = a ^ 2 * X.D (a' / a) := by
    rw [X.D.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  refine ⟨_, Submodule.subset_span ⟨a, h, a', frame_rank_monotone cl.valuation_ring_membership (single_sub_le _ P) h', rfl⟩, ?_⟩
  rw [e, cl.valuation_log_index_multiplicative_height_valuation_decompositio k F P _ _ (pow_ne_zero 2 a0) z0, P.valuation_nat_pow_scales cl.valuation_log_index_multiplicative_height_valuation_decompositio a0]
  refine ⟨mul_ne_zero (pow_ne_zero 2 a0) z0, ?_⟩
  simp only [add_zero, Finsupp.smul_apply, smul_eq_mul] at a1 ⊢
  omega

end power_condition

theorem witt_cross_product (cl : conjecture_bundle_reduced_basis_valuation) : frame_span_condition := by
  intro k K _ _ _ _ X hg
  have h := (power_condition.wronskian_span_satisfies_condition cl X hg).mul cl X (B := (17 : ℤ) • X.K + 0) (by
    simp only [add_zero, divisor_data.divisor_smul_coeff, cl.rank_formula_3 k K X]
    omega)
  have e : (32 : ℤ) • X.K + 0 = (15 : ℤ) • X.K + 0 + ((17 : ℤ) • X.K + 0) := by module
  unfold Frame.R at *
  rw [e, ← h, ← Submodule.span_eq (bounded_element_submodule k ((17 : ℤ) • X.K + 0)), Submodule.span_mul_span, Submodule.span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, ⟨a, h1, a', h2, rfl⟩, c, h3, rfl⟩
  exact ⟨a, h1, a', h2, c, h3, rfl⟩

end bounded_height_framework.scheme_height_bounds.main_arithmetic_geometry_results
