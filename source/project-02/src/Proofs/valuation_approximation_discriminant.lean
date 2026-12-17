import Proofs.norm_bound_approximation
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

namespace approximate_valuation_extension

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}


theorem antitone_ineq_nnreal {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) : neg_log x ≤ neg_log y ↔ y ≤ x := by
  unfold neg_log
  rw [neg_le_neg_iff, Real.log_le_log_iff (by exact_mod_cast hy) (by exact_mod_cast hx)]
  exact_mod_cast Iff.rfl

theorem matrix_identity_sum_eq_vector {r : ℕ} (v : Fin r → Ω) : ∑ i, v i • (1 : Matrix (Fin r) (Fin r) Ω) i = v := by
  ext j
  simp [Finset.sum_apply, Matrix.one_apply]

theorem rational_interpolation_bound (s δ J : ℝ) (hδ : 0 < δ) (left_kernel_of_one_minus_eps : -s < J) :
    ∃ q : ℚ, 0 ≤ q ∧ q ≤ 1 ∧ 0 ≤ s + q * J ∧ s + q * J ≤ max 0 s + δ := by
  by_cases hs : 0 ≤ s
  · exact ⟨0, le_rfl, zero_le_one, by simpa using hs, by simp [hs, hδ.le]⟩
  replace hs := not_le.1 hs
  have j_squared_eq_neg_one : 0 < J := by linarith
  have ha : -s / J < min 1 ((-s + δ) / J) := by
    refine lt_min ?_ ?_
    · rw [div_lt_one j_squared_eq_neg_one]; exact left_kernel_of_one_minus_eps
    · exact div_lt_div_of_pos_right (by linarith) j_squared_eq_neg_one
  obtain ⟨q, integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩ := exists_rat_btwn ha
  have h1 : -s < q * J := by rwa [div_lt_iff₀ j_squared_eq_neg_one] at integral_valued_implies_bounded_denominator
  have h2 : (q : ℝ) * J < -s + δ := by
    have := (lt_min_iff.1 norm_inv_two_rat_le_one).2
    rwa [lt_div_iff₀ j_squared_eq_neg_one] at this
  have h0 : (0 : ℝ) < q := lt_trans (div_pos (by linarith) j_squared_eq_neg_one) integral_valued_implies_bounded_denominator
  refine ⟨q, by exact_mod_cast h0.le, by exact_mod_cast (lt_min_iff.1 norm_inv_two_rat_le_one).1.le, by linarith, ?_⟩
  rw [max_eq_left hs.le]
  linarith

theorem mem_submodule_bot_iff (c : L) : t - algebraMap L Ω c ∈ (finite_intermediate_fields.app_bot : finite_intermediate_fields L t).1 := by
  have h := (⊥ : IntermediateField L⟮t⟯ Ω).algebraMap_mem
    ((⟨t, IntermediateField.mem_adjoin_simple_self L t⟩ : L⟮t⟯) - ⟨algebraMap L Ω c, L⟮t⟯.algebraMap_mem c⟩)
  simp only [map_sub] at h
  exact h

theorem valuation_approximation_uniqueness_valuation_approximation_and_discriminant (b : ring_hom_data L t) {c c' : L} (h : b.1 (t - algebraMap L Ω c) < 1)
    (h' : b.1 (t - algebraMap L Ω c') < 1) : c = c' := by
  by_contra kernel_nonzero
  have e := b.b_algebraMap_ne_zero (sub_ne_zero.2 (Ne.symm kernel_nonzero))
  have : b.1 (algebraMap L Ω (c' - c)) < 1 := by
    have : algebraMap L Ω (c' - c) = (t - algebraMap L Ω c) - (t - algebraMap L Ω c') := by
      rw [map_sub]; ring
    rw [this]
    exact lt_of_le_of_lt (b.1.map_sub _ _) (max_lt h h')
  exact absurd e this.ne

theorem finite_set_valuation_property (hB : transcendental_extension_setup L t) (extended_model : integral_valuation_structure L t) {p : ring_hom_data L t → Prop} (hp : generic_valuation_property p) (J : ℕ) :
    ∃ T : Finset L, T.card = J ∧ ∀ c ∈ T, ∀ b : ring_hom_data L t, b.1 (t - algebraMap L Ω c) < 1 → p b := by
  obtain ⟨s, hs⟩ := extended_model.finite finite_intermediate_fields.app_bot p hp
  have hfin : {c : L | ∃ b' ∈ s, b'.1 (t - algebraMap L Ω c) < 1}.Finite := by
    have h1 : (⋃ b' ∈ (s : Set (ring_hom_data L t)), {c : L | b'.1 (t - algebraMap L Ω c) < 1}).Finite :=
      s.finite_toSet.biUnion fun b' _ => Set.Subsingleton.finite fun c hc c' hc' => valuation_approximation_uniqueness_valuation_approximation_and_discriminant b' hc hc'
    refine h1.subset ?_
    rintro c ⟨b', hb', h⟩
    exact Set.mem_biUnion hb' h
  have := hB.char
  have : Infinite L := CharZero.infinite L
  obtain ⟨T, hT, hc⟩ := hfin.infinite_compl.exists_subset_card_eq J
  refine ⟨T, hc, fun c h_case b hb => (hs b).resolve_right ?_⟩
  rintro ⟨b', hb', e⟩
  exact hT h_case ⟨b', hb', by rwa [← e _ (mem_submodule_bot_iff c)]⟩



def localization_set (t : Ω) (T : Finset L) : Ω := ∏ c ∈ T, (t - algebraMap L Ω c)

theorem discriminant_nonzero_valuation_approximation_and_discriminant (hB : transcendental_extension_setup L t) (T : Finset L) : localization_set t T ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun c _ => sub_ne_zero.2 fun h => hB.trans ?_
  rw [h]
  exact isAlgebraic_algebraMap c

theorem exists_close_conjugate (b : ring_hom_data L t) (T : Finset L) (h : b.1 (localization_set t T) < 1) : ∃ c ∈ T,
    b.1 (t - algebraMap L Ω c) < 1 ∧ b.1 (localization_set t T) = b.1 (t - algebraMap L Ω c) ∧ b.1 t ≤ 1 := by
  obtain ⟨c, hc, hlt⟩ : ∃ c ∈ T, b.1 (t - algebraMap L Ω c) < 1 := by
    by_contra hn
    push Not at hn
    refine absurd h (not_lt.2 ?_)
    rw [localization_set, map_prod]
    exact Finset.one_le_prod hn
  refine ⟨c, hc, hlt, ?_, ?_⟩
  · rw [localization_set, map_prod, ← Finset.mul_prod_erase T _ hc, Finset.prod_eq_one, mul_one]
    intro c' hc'
    have kernel_nonzero : c ≠ c' := (Finset.ne_of_mem_erase hc').symm
    have e : t - algebraMap L Ω c' = (t - algebraMap L Ω c) + algebraMap L Ω (c - c') := by
      rw [map_sub]; ring
    rw [e, Valuation.map_add_eq_of_lt_right, b.b_algebraMap_ne_zero (sub_ne_zero.2 kernel_nonzero)]
    rwa [b.b_algebraMap_ne_zero (sub_ne_zero.2 kernel_nonzero)]
  · have e := b.1.map_add (t - algebraMap L Ω c) (algebraMap L Ω c)
    rw [sub_add_cancel] at e
    exact e.trans (max_le hlt.le (b.b_algebraMap_le_one c))

theorem log_discriminant_identity (b : ring_hom_data L t) (T : Finset L) :
    neg_log (b.1 (localization_set t T)) - T.card * neg_log (max 1 (b.1 t)) = if b.1 (localization_set t T) < 1 then neg_log (b.1 (localization_set t T)) else 0 := by
  split_ifs with h
  · obtain ⟨c, -, -, -, ht⟩ := exists_close_conjugate b T h
    simp [max_eq_left ht, valuation_one_eq_zero_reduced_basis_valuation]
  by_cases ht : b.1 t ≤ 1
  · have hle : b.1 (localization_set t T) ≤ 1 := by
      rw [localization_set, map_prod]
      exact Finset.prod_le_one fun c _ => b.1.map_sub_le ht (b.b_algebraMap_le_one c)
    have e : b.1 (localization_set t T) = 1 := le_antisymm hle (not_lt.1 h)
    simp [e, max_eq_left ht, valuation_one_eq_zero_reduced_basis_valuation]
  · push Not at ht
    have e : b.1 (localization_set t T) = b.1 t ^ T.card := by
      rw [localization_set, map_prod, ← Finset.prod_const]
      refine Finset.prod_congr rfl fun c _ => Valuation.map_sub_eq_of_lt_left _ ?_
      exact lt_of_le_of_lt (b.b_algebraMap_le_one c) ht
    rw [e, log_pow_nonneg, max_eq_right ht.le]
    ring



variable {r : ℕ}

theorem exists_bounded_valuation_matrix (k : main_prop_structure) (hB : transcendental_extension_setup L t) {ν : ring_hom_data L t → (Fin r → Ω) → ℝ≥0}
    (hν : admissible_norm ν (⊤ : Submodule Ω (Fin r → Ω))) (κ : Fin r → Ω) :
    generic_valuation_property fun b : ring_hom_data L t => orthogonal_basis b.1 (ν b) (1 : Matrix (Fin r) (Fin r) Ω) ∧ ∀ i, b.1 (κ i) ≤ 1 := by
  have dl := k.combined_axioms.degree L Ω t hB (Fin r → Ω) (Fin r → Ω) (Fin r → Ω)
  have homogeneous_submodule_as_span : Submodule.span Ω (Set.range (1 : Matrix (Fin r) (Fin r) Ω)) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun v => ?_
    rw [← matrix_identity_sum_eq_vector v]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hli : LinearIndependent Ω (1 : Matrix (Fin r) (Fin r) Ω) := by
    have e : (1 : Matrix (Fin r) (Fin r) Ω) = ⇑(Pi.basisFun Ω (Fin r)) := by
      ext i j
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [e]
    exact (Pi.basisFun Ω (Fin r)).linearIndependent
  have h1 := (dl.basis ν r (1 : Matrix (Fin r) (Fin r) Ω) (by rw [homogeneous_submodule_as_span]; exact hν) hli).2.2.2
  have h2 := valuation_bound_on_transcendental (k.local_existence_main hB) (Finset.univ.image κ)
  exact nonempty_prop_monotone ((k.local_existence_main hB).both _ _ h1 h2) fun b hb =>
    ⟨hb.1, fun i => (hb.2 (κ i) (Finset.mem_image_of_mem κ (Finset.mem_univ i))).1⟩

theorem exists_rational_root (hB : transcendental_extension_setup L t) (π : Ω) (q : ℚ) : ∃ u : Ω, u ^ q.den = π ^ q.num.toNat := by
  have := hB.closed
  exact IsAlgClosed.exists_pow_nat_eq _ q.den_pos

theorem root_nonzero_valuation_approximation_and_discriminant {π u : Ω} {q : ℚ} (hπ : π ≠ 0) (hu : u ^ q.den = π ^ q.num.toNat) : u ≠ 0 := by
  rintro rfl
  rw [zero_pow q.den_pos.ne'] at hu
  exact pow_ne_zero _ hπ hu.symm

theorem valuation_rational_power {b : Valuation Ω ℝ≥0} {π u : Ω} {q : ℚ} (hq : 0 ≤ q) (hu : u ^ q.den = π ^ q.num.toNat) :
    neg_log (b u) = q * neg_log (b π) := by
  have h := congrArg (fun x => neg_log (b x)) hu
  simp only [map_pow, log_pow_nonneg] at h
  have hn : ((q.num.toNat : ℕ) : ℝ) = q.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.2 hq)
  rw [hn] at h
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [Rat.cast_def, div_mul_eq_mul_div, eq_div_iff hd.ne']
  linarith

theorem valuation_rational_power_bound {b : Valuation Ω ℝ≥0} {π u : Ω} {q : ℚ} (zero_character_bounded_denominator : 0 ≤ q) (integral_valued_implies_bounded_denominator : q ≤ 1) (hπ : π ≠ 0)
    (hu : u ^ q.den = π ^ q.num.toNat) (h : b π < 1) : b u ≤ 1 ∧ b π ≤ b u := by
  have e := valuation_rational_power (b := b) zero_character_bounded_denominator hu
  have h_b_pi_pos : 0 < b π := zero_lt_iff.2 ((Valuation.ne_zero_iff b).2 hπ)
  have pu : 0 < b u := zero_lt_iff.2 ((Valuation.ne_zero_iff b).2 (root_nonzero_valuation_approximation_and_discriminant hπ hu))
  have relative_measure_of_cell_submodule : 0 ≤ neg_log (b π) := by
    rw [← valuation_one_eq_zero_reduced_basis_valuation]
    exact (antitone_ineq_nnreal one_pos h_b_pi_pos).2 h.le
  have h_deriv_ne_zero_3 : (q : ℝ) ≤ 1 := by exact_mod_cast integral_valued_implies_bounded_denominator
  have h_res_eq_zero : (0 : ℝ) ≤ q := by exact_mod_cast zero_character_bounded_denominator
  constructor
  · refine (antitone_ineq_nnreal one_pos pu).1 ?_
    rw [valuation_one_eq_zero_reduced_basis_valuation, e]
    exact mul_nonneg h_res_eq_zero relative_measure_of_cell_submodule
  · refine (antitone_ineq_nnreal pu h_b_pi_pos).1 ?_
    rw [e]
    exact mul_le_of_le_one_left relative_measure_of_cell_submodule h_deriv_ne_zero_3

def modified_valuation_def (ν : ring_hom_data L t → (Fin r → Ω) → ℝ≥0) (π : Ω) (u : Fin r → Ω) : ring_hom_data L t → (Fin r → Ω) → ℝ≥0 :=
  fun b v => if b.1 π < 1 then Finset.univ.sup fun i => b.1 (u i * v i) else ν b v

theorem modified_valuation_small_case {ν : ring_hom_data L t → (Fin r → Ω) → ℝ≥0} {π : Ω} {u : Fin r → Ω} {b : ring_hom_data L t} (h : b.1 π < 1)
    (v : Fin r → Ω) : modified_valuation_def ν π u b v = Finset.univ.sup fun i => b.1 (u i * v i) := by
  simp [modified_valuation_def, h]

theorem modified_valuation_large_case {ν : ring_hom_data L t → (Fin r → Ω) → ℝ≥0} {π : Ω} {u : Fin r → Ω} {b : ring_hom_data L t} (h : ¬b.1 π < 1)
    (v : Fin r → Ω) : modified_valuation_def ν π u b v = ν b v := by
  simp [modified_valuation_def, h]

theorem valuation_diagonal_matrix_identity (b : Valuation Ω ℝ≥0) {u : Fin r → Ω} (hu : ∀ i, u i ≠ 0) :
    orthogonal_basis b (fun v : Fin r → Ω => Finset.univ.sup fun i => b (u i * v i)) (Matrix.diagonal fun i => (u i)⁻¹) := by
  intro a
  have e : ∑ i, a i • (Matrix.diagonal fun i => (u i)⁻¹) i = fun j => a j * (u j)⁻¹ := by
    ext j
    simp [Finset.sum_apply, Matrix.diagonal_apply]
  simp only [e]
  refine Finset.sup_congr rfl fun i _ => ?_
  rw [mul_left_comm, mul_inv_cancel₀ (hu i), mul_one]

theorem diagonal_inverse_span_top {u : Fin r → Ω} (hu : ∀ i, u i ≠ 0) :
    Submodule.span Ω (Set.range (Matrix.diagonal fun i => (u i)⁻¹)) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun v => ?_
  have e : ∑ i, (v i * u i) • (Matrix.diagonal fun i => (u i)⁻¹) i = v := by
    ext j
    simp [Finset.sum_apply, Matrix.diagonal_apply, hu j]
  rw [← e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end approximate_valuation_extension

open approximate_valuation_extension

theorem main_result_prop_f_g_to_i : implication_prop_f_g_to_i := by
  intro k valuation_extension_property_via_adjoin hs_component L Ω _ _ _ t hB r ν hν κ ε hκ hε
  have extended_model := k.local_existence_main hB
  have hI := extended_model.integral_axioms_2
  have hA := extended_model.both
  obtain ⟨s, hs⟩ : ∃ s : Fin r → ℝ, ∀ i, s i = borel_step (Ω := Ω) ν (1 : Matrix (Fin r) (Fin r) Ω) i :=
    ⟨_, fun _ => rfl⟩
  have h_delta_nonneg : 0 < ε / (r + 1) := by positivity
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ : ∃ J : ℕ, ∀ i, -s i < J := by
    refine ⟨⌈∑ i, |s i|⌉₊ + 1, fun i => ?_⟩
    have h1 : -s i ≤ ∑ j, |s j| := (neg_le_abs (s i)).trans
      (Finset.single_le_sum (f := fun j => |s j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))
    push_cast
    linarith [Nat.le_ceil (∑ j, |s j|)]
  choose q zero_character_bounded_denominator integral_valued_implies_bounded_denominator h_interp_bound h_interp_bound_2 using fun i => rational_interpolation_bound (s i) (ε / (r + 1)) J h_delta_nonneg (left_kernel_of_one_minus_eps i)
  obtain ⟨T, h_bilinear_action, hT⟩ := finite_set_valuation_property hB extended_model (exists_bounded_valuation_matrix k hB hν κ) J
  have pi_ne_zero_2 : localization_set t T ≠ 0 := discriminant_nonzero_valuation_approximation_and_discriminant hB T
  choose u hu using fun i => exists_rational_root hB (localization_set t T) (q i)
  have hu0 : ∀ i, u i ≠ 0 := fun i => root_nonzero_valuation_approximation_and_discriminant pi_ne_zero_2 (hu i)
  have infimum_related_value : ∀ b : ring_hom_data L t, b.1 (localization_set t T) < 1 →
      (orthogonal_basis b.1 (ν b) (1 : Matrix (Fin r) (Fin r) Ω) ∧ ∀ i, b.1 (κ i) ≤ 1) ∧
        ∃ c ∈ T, b.1 (t - algebraMap L Ω c) < 1 ∧ b.1 (localization_set t T) = b.1 (t - algebraMap L Ω c) := by
    intro b h
    obtain ⟨c, hc, hlt, he, -⟩ := exists_close_conjugate b T h
    exact ⟨hT c hc b hlt, c, hc, hlt, he⟩
  have hle : modified_valuation_def ν (localization_set t T) u ≤ ν := by
    intro b v
    by_cases h : b.1 (localization_set t T) < 1
    · have h_witness_3 := (infimum_related_value b h).1.1 v
      rw [matrix_identity_sum_eq_vector] at h_witness_3
      rw [modified_valuation_small_case h, h_witness_3]
      refine Finset.sup_mono_fun fun i _ => ?_
      rw [map_mul]
      exact mul_le_of_le_one_left (by positivity) (valuation_rational_power_bound (zero_character_bounded_denominator i) (integral_valued_implies_bounded_denominator i) pi_ne_zero_2 (hu i) h).1
    · rw [modified_valuation_large_case h]
  have normalized_cross_term : admissible_norm (modified_valuation_def ν (localization_set t T) u) (⊤ : Submodule Ω (Fin r → Ω)) := by
    obtain ⟨hl, N, r', e, orthogonal_bracket_yields_scalar, hasFDeriv_re_of_hasDerivAt, hae⟩ := hν
    obtain ⟨N', hNN, hA', -⟩ := extended_model.level N
      (insert (localization_set t T) ((Finset.univ.image fun p : Fin r' × Fin r => e p.1 p.2) ∪ Finset.univ.image u))
    have fix : ∀ (γ : Ω ≃ₐ[N'.1] Ω) (x : Ω), x ∈ N'.1 → γ x = x := fun γ x hx => γ.commutes ⟨x, hx⟩
    refine ⟨fun b => ?_, N', r', e, orthogonal_bracket_yields_scalar, ?_, ?_⟩
    · by_cases h : b.1 (localization_set t T) < 1
      · exact ⟨r, _, diagonal_inverse_span_top hu0, (valuation_diagonal_matrix_identity b.1 hu0).congr fun v _ => (modified_valuation_small_case h v).symm⟩
      · exact (hl b).congr fun v _ => (modified_valuation_large_case h v).symm
    · intro γ b b' alg_hom_result a
      have h_ideal_fixed : γ (localization_set t T) = localization_set t T := fix γ _ (hA' _ (Finset.mem_insert_self _ _))
      have triple_y_one_one_y_inv : ∀ i, γ (u i) = u i := fun i => fix γ _ (hA' _ (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem u (Finset.mem_univ i)))))
      have algebraic_extension_formally_etale : ∀ i j, γ (e i j) = e i j := fun i j => fix γ _ (hA' _ (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image_of_mem (fun p : Fin r' × Fin r => e p.1 p.2)
          (Finset.mem_univ (i, j))))))
      have hb : b'.1 (localization_set t T) = b.1 (localization_set t T) := by rw [alg_hom_result, h_ideal_fixed]
      by_cases h : b.1 (localization_set t T) < 1
      · rw [modified_valuation_small_case h, modified_valuation_small_case (hb ▸ h)]
        refine Finset.sup_congr rfl fun i _ => ?_
        have key : γ ((∑ j, a j • e j) i) = (∑ j, γ (a j) • e j) i := by
          simp [Finset.sum_apply, map_sum, map_mul, algebraic_extension_formally_etale]
        rw [alg_hom_result, map_mul, triple_y_one_one_y_inv, key]
      · rw [modified_valuation_large_case h, modified_valuation_large_case (by rwa [hb])]
        exact hasFDeriv_re_of_hasDerivAt (quadratic_integral_bound hNN γ) b b' alg_hom_result a
    · obtain ⟨a, ha, hp⟩ := hA _ _ hae (⟨localization_set t T, pi_ne_zero_2, fun b hb => hb⟩ : generic_valuation_property fun b : ring_hom_data L t => b.1 (localization_set t T) = 1)
      refine ⟨a, ha, fun b hb => (hp b hb).1.congr fun v _ => (modified_valuation_large_case ?_ v).symm⟩
      rw [(hp b hb).2]
      exact lt_irrefl 1
  have nonvanishing_log_representation : finite_approximation_set_exists (modified_valuation_def ν (localization_set t T) u) κ := by
    obtain ⟨Z, morphism_evaluation_at_points⟩ := hκ
    refine ⟨Z ∪ T, fun b => ?_⟩
    by_cases h : b.1 (localization_set t T) < 1
    · obtain ⟨⟨-, h_kappa_ge_one⟩, c, hc, -, he⟩ := infimum_related_value b h
      refine ⟨c, Finset.mem_union_right _ hc, fun v frame_derivative_formula => ?_⟩
      rw [modified_valuation_small_case h, Finset.sup_le_iff] at frame_derivative_formula
      rw [dotProduct, Finset.sum_mul]
      refine Valuation.map_sum_le _ fun i _ => ?_
      have h2 := (valuation_rational_power_bound (zero_character_bounded_denominator i) (integral_valued_implies_bounded_denominator i) pi_ne_zero_2 (hu i) h).2
      have tendsto_v := frame_derivative_formula i (Finset.mem_univ i)
      rw [map_mul] at tendsto_v
      rw [map_mul, map_mul, ← he]
      calc b.1 (κ i) * b.1 (v i) * b.1 (localization_set t T) ≤ 1 * b.1 (v i) * b.1 (u i) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (h_kappa_ge_one i) (by positivity)) h2 (by positivity) (by positivity)
        _ = b.1 (u i) * b.1 (v i) := by ring
        _ ≤ 1 := tendsto_v
    · obtain ⟨c, hc, h_s_c_ne_zero⟩ := morphism_evaluation_at_points b
      exact ⟨c, Finset.mem_union_left _ hc, fun v frame_derivative_formula => h_s_c_ne_zero v (by rwa [modified_valuation_large_case h] at frame_derivative_formula)⟩
  obtain ⟨⟨m, hm⟩, -, hdiag⟩ := hs_component L Ω t hB r ν hν 1 (by simp)
  obtain ⟨-, hsum', h_diag_im_bound⟩ := hs_component L Ω t hB r (modified_valuation_def ν (localization_set t T) u) normalized_cross_term 1 (by simp)
  let m₀ : ring_hom_data L t → Matrix (Fin r) (Fin r) Ω := fun b => if b.1 (localization_set t T) < 1 then 1 else m b
  let m₁ : ring_hom_data L t → Matrix (Fin r) (Fin r) Ω := fun b =>
    if b.1 (localization_set t T) < 1 then Matrix.diagonal (fun i => (u i)⁻¹) else m b
  have valuation_subring_integral_2 : derivation_on_polynomial_ring ν 1 m₀ := by
    intro b
    by_cases h : b.1 (localization_set t T) < 1
    · simp only [m₀, h, ite_true, Matrix.mul_one]
      exact ⟨fun i j hij => Matrix.one_apply_ne (ne_of_lt hij), (infimum_related_value b h).1.1⟩
    · simp only [m₀, h, ite_false]
      exact hm b
  have analytic_approx : derivation_on_polynomial_ring (modified_valuation_def ν (localization_set t T) u) 1 m₁ := by
    intro b
    by_cases h : b.1 (localization_set t T) < 1
    · simp only [m₁, h, ite_true, Matrix.mul_one]
      exact ⟨fun i j hij => Matrix.diagonal_apply_ne _ (ne_of_lt hij),
        (valuation_diagonal_matrix_identity b.1 hu0).congr fun v _ => (modified_valuation_small_case h v).symm⟩
    · simp only [m₁, h, ite_false]
      exact ⟨(hm b).1, (hm b).2.congr fun v _ => (modified_valuation_large_case h v).symm⟩
  have product_gaussian_measure := valuation_extension_property_via_adjoin.valuation_growth L Ω t hB
  have hP := extended_model.product (localization_set t T) pi_ne_zero_2
  let φ : ring_hom_data L t → ℝ := fun b => neg_log (b.1 (localization_set t T)) - T.card * neg_log (max 1 (b.1 t))
  have phi_comp_i_eq_s : finite_dg_structure φ := finite_dg_structure.map₂ hA (fun x y => x - T.card * y) (by simp) hP.1 product_gaussian_measure.1
  have h_max_ideal_prop : step_mean φ = J := by
    have pfaffian_as_determinant_of_submatrix : finite_dg_structure ((T.card : ℝ) • fun b : ring_hom_data L t => neg_log (max 1 (b.1 t))) :=
      finite_dg_structure.map₂ hA (fun x _ => T.card * x) (by simp) product_gaussian_measure.1 product_gaussian_measure.1
    have e1 : φ = (fun b => neg_log (b.1 (localization_set t T))) - (T.card : ℝ) • (fun b : ring_hom_data L t => neg_log (max 1 (b.1 t))) := by
      funext b
      simp [φ]
    rw [e1, hI.sub_2 hA hP.1 pfaffian_as_determinant_of_submatrix, hI.smul _ _ product_gaussian_measure.1, hP.2, product_gaussian_measure.2.1, h_bilinear_action]
    ring
  have reduce_polynomial_identity_to_S : ∀ i, borel_step (Ω := Ω) (modified_valuation_def ν (localization_set t T) u) (1 : Matrix (Fin r) (Fin r) Ω) i = s i + q i * J := by
    intro i
    obtain ⟨-, hs0, hm0⟩ := hdiag m₀ valuation_subring_integral_2 i
    obtain ⟨-, -, hm1⟩ := h_diag_im_bound m₁ analytic_approx i
    have hqs : finite_dg_structure ((q i : ℝ) • φ) := finite_dg_structure.map₂ hA (fun x _ => q i * x) (by simp) phi_comp_i_eq_s phi_comp_i_eq_s
    have existence_special_eigenvector : (fun b : ring_hom_data L t => -neg_log (b.1 (m₁ b i i))) = (fun b => -neg_log (b.1 (m₀ b i i))) + (q i : ℝ) • φ := by
      funext b
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, m₀, m₁, φ]
      rw [log_discriminant_identity b T]
      by_cases h : b.1 (localization_set t T) < 1
      · simp only [h, ite_true, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, map_one, valuation_one_eq_zero_reduced_basis_valuation, map_inv₀, valuation_inv_reduced_basis_valuation,
          valuation_rational_power (b := b.1) (zero_character_bounded_denominator i) (hu i)]
        ring
      · simp only [h, ite_false]
        ring
    rw [← hm1, existence_special_eigenvector, hI.add _ _ hs0 hqs, hI.smul _ _ phi_comp_i_eq_s, hm0, h_max_ideal_prop, hs]
  refine ⟨modified_valuation_def ν (localization_set t T) u, normalized_cross_term, hle, nonvanishing_log_representation, fun i => ?_, ?_⟩
  · rw [reduce_polynomial_identity_to_S i]
    exact h_interp_bound i
  · rw [← hsum']
    simp only [reduce_polynomial_identity_to_S]
    have hr : (r : ℝ) * (ε / (r + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    calc ∑ i, (s i + q i * J) ≤ ∑ i, (max 0 (s i) + ε / (r + 1)) :=
          Finset.sum_le_sum fun i _ => h_interp_bound_2 i
      _ = ∑ i, max 0 (s i) + r * (ε / (r + 1)) := by
          rw [Finset.sum_add_distrib]
          simp
      _ ≤ ∑ i, max 0 (borel_step (Ω := Ω) ν (1 : Matrix (Fin r) (Fin r) Ω) i) + ε := by
          simp only [hs]
          linarith

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
