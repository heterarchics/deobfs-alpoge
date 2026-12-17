import Proofs.reduced_basis_valuation
import Proofs.valuation_ring_hom_props_3
import Proofs.laurent_series_valuation_3

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation

open IntermediateField Module
open scoped NNReal Classical

namespace submodule_valuation_bounds

open Finset

variable {L K X : Type} [Field L] [Field K] [Algebra L K] [alg_closed_char_zero_with_transcendental_ext L K] [AddCommGroup X] [Module L X]
  [Module.Finite L X]

theorem step_indicator_diff_orthogonal_pair_lattice_steps (hC : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation L K) (l : X →ₗ[L] K) (m : ℤ) (U : Submodule L X)
    (h : ∀ u ∈ U, P.upper_tail_sup m (l u)) (k : ℕ) :
    ∃ U' ≤ U, finrank L U ≤ finrank L U' + k ∧ ∀ u ∈ U', P.upper_tail_sup (m + k) (l u) := by
  induction k with
  | zero => exact ⟨U, le_rfl, le_rfl, by simpa using h⟩
  | succ k ih =>
    obtain ⟨U', h1, h2, h3⟩ := ih
    have z0 := P.valuation_uniformizer_is_nonzero hC.h_val_surjective
    have label_set : ∀ n : ℤ, P.upper_tail_sup n (P.frame_K_of_other_place ^ n) := fun n =>
      .inr (by rw [P.valuation_int_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio z0, P.valuation_uniformizer_val hC.h_val_surjective, mul_one])
    have reg : ∀ u : U', P.upper_tail_sup 0 (l u * P.frame_K_of_other_place ^ (-(m + k))) := fun u =>
      add_neg_cancel (m + k) ▸ P.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (h3 u u.2) (label_set _)
    let f : U' →ₗ[L] L := ⟨⟨fun u => P.val (l u * P.frame_K_of_other_place ^ (-(m + k))), fun u v => by
      rw [← P.val_add_height_bound_valuation_framework hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (reg u) (reg v), ← add_mul, ← map_add]
      rfl⟩, fun c u => by
      simp only [Submodule.coe_smul, map_smul, RingHom.id_apply, smul_eq_mul]
      rw [Algebra.smul_def, mul_assoc, P.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx
        (P.zero_algebraMap hC.trivial_on_base c) (reg u), P.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx]⟩
    refine ⟨(LinearMap.ker f).map U'.subtype, (Submodule.map_subtype_le _ _).trans h1, ?_, ?_⟩
    · have h4 := f.finrank_range_add_finrank_ker
      have h5 := (LinearMap.range f).finrank_le
      rw [finrank_self] at h5
      rw [Submodule.finrank_map_subtype_eq]
      omega
    · rintro _ ⟨u, hu, rfl⟩
      have h4 := P.val_residue_exists hC.val_residue_approx (reg u)
      rw [show P.val _ = 0 from hu, map_zero, sub_zero] at h4
      have h5 := P.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio h4 (label_set (m + k))
      rw [mul_assoc, ← zpow_add₀ z0, neg_add_cancel, zpow_zero, mul_one] at h5
      exact P.val_mono_valuation_algebraic_properties_3 (by push_cast; omega) h5

theorem simultaneous_submodule_valuation_bound (hC : conjecture_bundle_reduced_basis_valuation) {ι : Type} (P : ι → valuation_subring_data_reduced_basis_valuation L K) (l : ι → X →ₗ[L] K) (m : ℤ) (k : ι → ℕ) (s : Finset ι)
    (h : ∀ i ∈ s, ∀ u, (P i).upper_tail_sup m (l i u)) :
    ∃ U : Submodule L X, finrank L X ≤ finrank L U + ∑ i ∈ s, k i ∧ ∀ i ∈ s, ∀ u ∈ U, (P i).upper_tail_sup (m + k i) (l i u) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨⊤, by simp, by simp⟩
  | insert i s hi ih =>
    obtain ⟨U, h1, h2⟩ := ih fun j hj => h j (mem_insert_of_mem hj)
    obtain ⟨U', h3, h4, h5⟩ := step_indicator_diff_orthogonal_pair_lattice_steps hC (P i) (l i) m U (fun u _ => h i (mem_insert_self _ _) u) (k i)
    refine ⟨U', by rw [sum_insert hi]; omega, fun j hj u hu => ?_⟩
    rcases mem_insert.1 hj with rfl | hj
    · exact h5 u hu
    · exact h2 j hj u (h3 hu)

theorem invertible_matrix_span_and_det {Ω V : Type} [Field Ω] (b : Valuation Ω ℝ≥0)
    [AddCommGroup V] [Module Ω V] (h : valuation_lattice_structure Ω V V b) {ν : V → ℝ≥0} {r : ℕ} {e : Fin r → V}
    {g : Matrix (Fin r) (Fin r) Ω} (hg : g.det ≠ 0) (on : orthogonal_basis b ν fun i => ∑ j, g i j • e j) :
    neg_log (atom_2 Ω ν e) = -neg_log (b g.det) ∧
      Submodule.span Ω (Set.range fun i => ∑ j, g i j • e j) = .span Ω (Set.range e) := by
  have e1 : ∀ i, ∑ j, g⁻¹ i j • ∑ k, g j k • e k = e i := fun i => by
    simp only [smul_sum, smul_smul]
    rw [sum_comm]
    simp [← sum_smul, ← Matrix.mul_apply, Matrix.nonsing_inv_mul _ (Ne.isUnit hg), Matrix.one_apply]
  have := h.det_divided_formula ν r _ g⁻¹ on
  simp only [e1] at this
  refine ⟨by rw [this, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', map_inv₀, valuation_inv_reduced_basis_valuation],
    le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)⟩ <;> rintro _ ⟨i, rfl⟩
  · exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · exact e1 i ▸ sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem matrix_valuation_factorization {N : Type} [Field N] (b : Valuation N ℝ≥0) {r : ℕ} (h : valuation_lattice_structure N (Fin r → N) (Fin r → N) b)
    (μ : (Fin r → N) → ℝ≥0) (g : Matrix (Fin r) (Fin r) N) (hg : orthogonal_basis b μ g) :
    g.det ≠ 0 ∧ ∃ (l : Fin r → (Fin r → N) →ₗ[N] N) (c : Fin r → N), (∀ i, c i ≠ 0) ∧
      neg_log (b g.det) = ∑ i, neg_log (b (c i)) ∧ (∀ a s, (∀ i, b (a i) ≤ s) → ∀ i, b (l i a) ≤ s) ∧
      ∀ a s, (∀ i, b (l i a / c i) ≤ s) → μ a ≤ s := by
  have row : ∀ g : Matrix (Fin r) (Fin r) N, (fun i => ∑ j, g i j • (Pi.single j 1 : Fin r → N)) = g := fun g => by
    ext i j
    simp [Finset.sum_apply, Pi.single_apply]
  have dt : ∀ {μ} {g : Matrix (Fin r) (Fin r) N}, orthogonal_basis b μ g → g.det ≠ 0 := fun h =>
    ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 h.linear_independent_preserved)).ne_zero
  have twisted_sum_map : ∀ {μ} {g : Matrix (Fin r) (Fin r) N}, orthogonal_basis b μ g →
      neg_log (atom_2 N μ fun j => Pi.single j 1) = -neg_log (b g.det) := fun k =>
    (invertible_matrix_span_and_det b h (dt k) (by rwa [row])).1
  have sp : ∀ {μ} {g : Matrix (Fin r) (Fin r) N}, orthogonal_basis b μ g → has_orthogonal_basis b μ ⊤ := fun k =>
    ⟨r, _, Submodule.eq_top_of_finrank_eq (by rw [has_orthogonal_basis.finrank_eq_span_dim k rfl]; simp), k⟩
  have analytic_factorization_through_s : orthogonal_basis b (fun a => univ.sup fun i => b (a i)) (1 : Matrix (Fin r) (Fin r) N) := fun a => by
    simp [Finset.sum_apply, Matrix.one_apply]
  obtain ⟨r', f, c, f1, f2, parametric_hypotheses_imply_cardinality_bound, -⟩ := h.common _ μ ⊤ (sp analytic_factorization_through_s) (sp hg)
  obtain rfl : r = r' := by simpa using has_orthogonal_basis.finrank_eq_span_dim f2 f1
  have c0 : ∀ i, c i ≠ 0 := fun i e => parametric_hypotheses_imply_cardinality_bound.linear_independent_preserved.ne_zero i (by rw [e, zero_smul])
  let B := Basis.mk f2.linear_independent_preserved f1.ge
  have hB : ∀ a, ∑ i, B.coord i a • f i = a := fun a => by simpa [B] using B.sum_repr a
  refine ⟨dt hg, B.coord, c, c0, ?_, fun a s ha i => ?_, fun a s ha => ?_⟩
  · have h1 := (twisted_sum_map hg).symm.trans (twisted_sum_map (g := .of fun i j => c i * Matrix.of f i j) parametric_hypotheses_imply_cardinality_bound)
    have h2 := (twisted_sum_map analytic_factorization_through_s).symm.trans (twisted_sum_map (g := .of f) f2)
    rw [Matrix.det_mul_column, map_mul, map_prod, log_mul_nonneg (prod_ne_zero_iff.2 fun i _ => b.ne_zero_iff.2 (c0 i))
      (b.ne_zero_iff.2 (dt (g := .of f) f2)), valuation_finset_prod_reduced_basis_valuation _ _ fun i _ => b.ne_zero_iff.2 (c0 i)] at h1
    rw [Matrix.det_one, map_one, valuation_one_eq_zero_reduced_basis_valuation] at h2
    linarith
  · have := f2 fun i => B.coord i a
    rw [hB] at this
    exact ((le_sup (f := fun i => b (B.coord i a)) (mem_univ i)).trans_eq this.symm).trans
      (Finset.sup_le fun i _ => ha i)
  · have := parametric_hypotheses_imply_cardinality_bound fun i => B.coord i a / c i
    simp only [smul_smul, div_mul_cancel₀ _ (c0 _), hB] at this
    exact this.trans_le (Finset.sup_le fun i _ => ha i)

end submodule_valuation_bounds

set_option maxHeartbeats 800000 in
open submodule_valuation_bounds Finset in
theorem prop_chain_with_seven_hypotheses_holds : seven_hypotheses_imply_uniform_density_gap := by
  intro hN hM hC _ hB hL L Ω _ _ _ t hb N
  have left_mul_end := hM L Ω t hb
  obtain ⟨cur, π, πs, pi_finsupp_prob_eq, h_card_bound_46, h_card_bound_26, -⟩ := left_mul_end.nonempty_extension_existence_valuation_ideal_multiplicative_properties N
  have fin := N.2
  have drop_first_var_aeval : (0 : ℝ) < finrank L⟮t⟯ N.1 := Nat.cast_pos.2 finrank_pos
  refine ⟨(genus_2 L N.1 + 1) / finrank L⟮t⟯ N.1, fun V _ _ ν r e poly_f li ⟨rat, complement_implies_zeta_complement⟩ ad => ?_⟩
  obtain ⟨-, mv, -, ring_hom_equiv_iterate_growth_monotonicity⟩ := hB L Ω t hb V V V ν r e ad li
  let B : ring_hom_data L t → ℤ → ℝ≥0 := fun b m => ⟨Real.exp (-(m * b.stdBasis_x N)), (Real.exp_pos _).le⟩
  have h_lin_indep_16 : ∀ b m, neg_log (B b m) = m * b.stdBasis_x N := fun b m => by
    change -Real.log (Real.exp _) = _
    rw [Real.log_exp, neg_neg]
  have ge : ∀ (b : ring_hom_data L t) m (x : N.1), (π b).upper_tail_sup m x ↔ b.1 x ≤ B b m := fun b m x => by
    rcases eq_or_ne x 0 with rfl | h
    · simp [valuation_subring_data_reduced_basis_valuation.upper_tail_sup]
    have h1 : (0 : ℝ) < b.1 x := NNReal.coe_pos.2 (pos_iff_ne_zero.2 (b.1.ne_zero_iff.2 (by simpa using h)))
    rw [(π b).iff_le_valuation h, ← NNReal.coe_le_coe, show (B b m : ℝ) = Real.exp _ from rfl,
      ← Real.log_le_iff_le_exp h1, le_neg, ← neg_log, h_card_bound_46, mul_le_mul_iff_left₀ (left_mul_end.pair_AD_satisfies N b).1, Int.cast_le]
  have comb : ∀ (a : Fin r → Ω) (g : Matrix (Fin r) (Fin r) Ω),
      ∑ i, a i • ∑ j, g i j • e j = ∑ j, (∑ i, a i * g i j) • e j := fun a g => by
    simp only [smul_sum, smul_smul, sum_smul]
    exact sum_comm
  have loc : ∀ P : valuation_subring_data_reduced_basis_valuation L N.1, ∃ (l : Fin r → (Fin r → N.1) →ₗ[N.1] N.1) (o : Fin r → ℤ),
      (∀ a m, (∀ i, P.upper_tail_sup m (a i)) → ∀ i, P.upper_tail_sup m (l i a)) ∧ ∀ b, π b = P →
        neg_log (atom_2 Ω (ν b) e) = -(∑ i, o i : ℤ) * b.stdBasis_x N ∧
        ∀ a m, (∀ i, P.upper_tail_sup (m + o i) (l i a)) → ν b (∑ i, (a i : Ω) • e i) ≤ B b m := fun P => by
    obtain ⟨b, rfl⟩ := πs P
    obtain ⟨g, g1, g2⟩ := complement_implies_zeta_complement b
    obtain ⟨g, rfl⟩ : ∃ g' : Matrix (Fin r) (Fin r) N.1, (algebraMap N.1 Ω).mapMatrix g' = g :=
      ⟨fun i j => ⟨_, g1 i j⟩, rfl⟩
    obtain ⟨d0, l, c, c0, s1, s2, main_theorem_chain_2_main_implication_chains⟩ := matrix_valuation_factorization (b.1.comap (algebraMap N.1 Ω)) (hN _ _ _ _)
      (fun a => ν b (∑ i, (a i : Ω) • e i)) g fun a => by
        refine Eq.trans (congrArg (ν b) ?_) (g2 fun i => a i)
        rw [comb]
        simp [Finset.sum_apply]
    refine ⟨l, fun i => (π b).to_fin_conversion (c i), fun a m h i => (ge _ _ _).2 (s2 a _ (fun i => (ge _ _ _).1 (h i)) i),
      fun b' h => ?_⟩
    have T_r_determine_point := (pi_finsupp_prob_eq b b').1 h.symm
    obtain ⟨γ, hγ⟩ := left_mul_end.conj N b b' T_r_determine_point
    have hu : b'.stdBasis_x N = b.stdBasis_x N := by
      obtain ⟨z, hz⟩ := hC.h_val_surjective L N.1 (π b)
      simpa [h, hz] using (h_card_bound_46 b' z).symm.trans ((congrArg neg_log (T_r_determine_point z z.2).symm).trans (h_card_bound_46 b z))
    refine ⟨?_, fun a m ha => ?_⟩
    · rw [(invertible_matrix_span_and_det b'.1 (hN _ _ _ _) (g := (algebraMap N.1 Ω).mapMatrix g) (by
        rw [← RingHom.map_det]; exact (_root_.map_ne_zero _).2 d0) fun a => by
          rw [comb, rat γ b b' hγ]
          simp only [map_sum, map_mul, hγ (a _), RingHom.mapMatrix_apply, Matrix.map_apply, AlgEquiv.commutes]
          exact (congrArg (ν b) (comb _ _).symm).trans (g2 fun i => γ (a i))).1, ← RingHom.map_det, hu,
        Int.cast_sum, neg_mul, sum_mul]
      exact congrArg _ (((congrArg neg_log (T_r_determine_point _ g.det.2).symm).trans s1).trans (sum_congr rfl fun i _ => h_card_bound_46 b _))
    · rw [rat γ b b' hγ, show B b' m = B b m from NNReal.eq (congrArg (fun x => Real.exp (-(m * x))) hu)]
      refine (le_of_eq (congrArg (ν b) (sum_congr rfl fun i _ => congrArg (· • e i) (γ.commutes (a i))))).trans
        (main_theorem_chain_2_main_implication_chains a _ fun i => (ge b m (l i a / c i)).1 ?_)
      simpa [div_eq_mul_inv] using (π b).field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (ha i) (.inr ((π b).valuation_inv_negates hC.valuation_log_index_multiplicative_height_valuation_decompositio (c0 i)).ge)
  choose l o l1 q_times_H1_times_exp_le_H1_pi using loc
  obtain ⟨s, hs⟩ := left_mul_end.finite N _ ring_hom_equiv_iterate_growth_monotonicity
  obtain ⟨P₀⟩ := (hC.infinitely_many_valuations_2 L N.1).nonempty
  obtain ⟨S, S0, S1⟩ : ∃ S : Finset (valuation_subring_data_reduced_basis_valuation L N.1), P₀ ∈ S ∧ ∀ b, π b ∉ S → orthogonal_basis b.1 (ν b) e :=
    ⟨insert P₀ (s.image π), mem_insert_self _ _, fun b h => (hs b).resolve_right fun ⟨b', h1, h2⟩ =>
      h (mem_insert_of_mem (mem_image.2 ⟨b', h1, ((pi_finsupp_prob_eq b b').2 h2).symm⟩))⟩
  have ind : ∀ {R : Type} [AddCommMonoid R] (f : valuation_subring_data_reduced_basis_valuation L N.1 → R) P,
      (∑ Q ∈ S, Finsupp.single Q (f Q)) P = if P ∈ S then f P else 0 := fun f P => by
    simp [Finsupp.finset_sum_apply, Finsupp.single_apply]
  have tot : ∀ {R : Type} [AddCommMonoid R] (f : valuation_subring_data_reduced_basis_valuation L N.1 → R),
      (∑ Q ∈ S, Finsupp.single Q (f Q)).sum (fun _ x => x) = ∑ Q ∈ S, f Q := fun f => by
    rw [← Finsupp.sum_finset_sum_index (fun _ => rfl) fun _ _ _ => rfl]
    simp
  have dA : volume_of_submodule ν (.span Ω (Set.range e)) = -(∑ P ∈ S, ∑ i, o P i : ℤ) / finrank L⟮t⟯ N.1 := by
    rw [mv, Int.cast_sum, ← sum_neg_distrib, ← tot, ← (h_card_bound_26 _).2]
    refine congrArg step_mean (funext fun b => ?_)
    rw [ind]
    split_ifs with h
    · exact (q_times_H1_times_exp_le_H1_pi _ b rfl).1
    · simpa [Matrix.one_apply, valuation_one_eq_zero_reduced_basis_valuation] using congrArg neg_log ((hN Ω V V b.1).det_divided_formula _ _ _ 1 (S1 b h))
  generalize hD : ∑ P ∈ S, ∑ i, o P i = D at dA
  have r1 : (0 : ℤ) < r := by exact_mod_cast poly_f
  have n1 := Int.mul_ediv_self_le (x := -D - r * genus_2 L N.1) r1.ne'
  have shift_two_2 := Int.lt_mul_ediv_self_add (x := -D - r * genus_2 L N.1) r1
  generalize (-D - r * genus_2 L N.1) / r = n at n1 shift_two_2
  obtain ⟨c, c1, c2⟩ : ∃ c : ℤ, 2 * genus_2 L N.1 ≤ c ∧
      ∀ p ∈ S ×ˢ univ, 0 ≤ c + (Finsupp.single P₀ n p.1 + o p.1 p.2) := by
    obtain ⟨c, hc⟩ := ((S ×ˢ univ).image fun p => -(Finsupp.single P₀ n p.1 + o p.1 p.2)).exists_le
    exact ⟨max _ c, le_max_left _ _, fun p hp => by have := hc _ (mem_image_of_mem _ hp); omega⟩
  let E : divisor_data L N.1 := ∑ Q ∈ S, .single Q c
  have lifted_point_value : E.degree_2 = S.card * c := (tot _).trans (by simp)
  have kth_power_subalgebra_galois_action : (1 : ℤ) ≤ S.card := by exact_mod_cast card_pos.2 ⟨_, S0⟩
  have rk := hC.finrank_degree L N.1 E (by nlinarith)
  have := hC.h_finite_dim_7 L N.1 E
  have : Module.Free L (bounded_element_submodule L E) := .of_divisionRing L _
  have mem : ∀ (u : Fin r → bounded_element_submodule L E) i (P : valuation_subring_data_reduced_basis_valuation L N.1), P.upper_tail_sup (-if P ∈ S then c else 0) (u i).1 := fun u i P =>
    ind (fun _ => c) P ▸ (hC.valuation_ring_membership _ _ _ _).1 (u i).2 P
  obtain ⟨U, u1, primrec_snd_unpair⟩ := simultaneous_submodule_valuation_bound hC (X := Fin r → bounded_element_submodule L E) (fun p : valuation_subring_data_reduced_basis_valuation L N.1 × Fin r => p.1)
    (fun p => (l p.1 p.2).restrictScalars L ∘ₗ (bounded_element_submodule L E).subtype.compLeft (Fin r)) (-c)
    (fun p => (c + (Finsupp.single P₀ n p.1 + o p.1 p.2)).toNat) (S ×ˢ univ) fun p hp u =>
      l1 _ _ _ (fun i => by simpa [(mem_product.1 hp).1] using mem u i p.1) _
  have haar_measure_def : ((∑ p ∈ S ×ˢ univ, (c + (Finsupp.single P₀ n p.1 + o p.1 p.2)).toNat : ℕ) : ℤ) =
      r * (S.card * c) + r * n + D := by
    rw [Nat.cast_sum, sum_congr rfl fun p hp => Int.toNat_of_nonneg (c2 p hp), sum_product, ← hD]
    simp [sum_add_distrib, Finsupp.single_apply, S0]
    ring
  obtain ⟨u, hu, u0⟩ := U.exists_mem_ne_zero_of_ne_bot (by
    rintro rfl
    rw [finrank_bot, zero_add, finrank_pi_fintype, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      ← Nat.cast_le (α := ℤ), haar_measure_def, Nat.cast_mul, rk, lifted_point_value] at u1
    linarith)
  have m : ∑ i, ((u i).1 : Ω) • e i ∈ Submodule.span Ω (Set.range e) :=
    sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have z : ∑ i, ((u i).1 : Ω) • e i ≠ 0 := fun h => u0 (funext fun i => by
    simpa using Fintype.linearIndependent_iff.1 li _ h i)
  obtain ⟨s1, m1⟩ := h_card_bound_26 (.single P₀ n)
  refine ⟨_, m, z, le_trans ?_ (left_mul_end.integral_axioms_2.mono left_mul_end.both s1 (hL L Ω t hb V V V ν _ _ ad m z).1 fun b => ?_)⟩
  · have r2 : (0 : ℝ) < r := by exact_mod_cast poly_f
    have degree_triple : (-D - r * genus_2 L N.1 : ℝ) < r * n + r := by exact_mod_cast shift_two_2
    rw [m1, dA, Finsupp.sum_single_index rfl, div_right_comm, ← sub_div]
    refine div_le_div_of_nonneg_right (sub_le_iff_le_add.2 ((div_le_iff₀ r2).2 ?_)) drop_first_var_aeval.le
    linarith
  · have pos : 0 < ν b (∑ i, ((u i).1 : Ω) • e i) := pos_iff_ne_zero.2 fun h => z (by
      obtain ⟨r', f, f1, f2⟩ := ad.1 b
      obtain ⟨a, ha⟩ := orthogonal_basis.basis_image_in_span _ (f1.ge m)
      have := ((f2 a).symm.trans (congrArg (ν b) ha.symm)).trans h
      rw [ha]
      exact sum_eq_zero fun i _ => by
        rw [b.1.zero_iff.1 (le_zero_iff.1 ((le_sup (f := fun i => b.1 (a i)) (mem_univ i)).trans_eq this)), zero_smul])
    refine le_trans (le_of_eq ?_) (valuation_antitone_reduced_basis_valuation_2 pos (y := B b (Finsupp.single P₀ n (π b))) ?_)
    · simp [h_lin_indep_16, Finsupp.single_apply]
    by_cases h : π b ∈ S
    · refine (q_times_H1_times_exp_le_H1_pi _ b rfl).2 (fun i => (u i).1) _ fun i => ?_
      have h1 := mem_product.2 (show (π b, i).1 ∈ S ∧ (π b, i).2 ∈ univ from ⟨h, mem_univ i⟩)
      have := primrec_snd_unpair _ h1 u hu
      rwa [Int.toNat_of_nonneg (c2 _ h1), neg_add_cancel_left] at this
    · rw [S1 b h, Finsupp.single_eq_of_ne (show π b ≠ P₀ from fun e => h (e ▸ S0))]
      exact Finset.sup_le fun i _ => (ge _ _ _).1 (by simpa [h] using mem u i (π b))

end bounded_height_framework.reduced_basis_valuation
