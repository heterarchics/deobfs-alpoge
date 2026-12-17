module
public import Proofs.geometric_height_statements
public import Proofs.valuation_subring_stalk
public import Proofs.valuation_subring_separation
public import Proofs.germ_unit_nonvanishing_point
public import Proofs.atlas_covering_extension
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Ideal.Colon

@[expose] public section

noncomputable section

namespace bounded_height_framework.distance_completeness.geometric_height_bound_statements
open AlgebraicGeometry NumberField Finset bounded_height_framework.V.extended_scheme_height_properties proper_integral_group_object_etale_derivations_galois_spectrum

namespace taylor_coefficient_norm_bounds

section Norms
variable (hL : product_formula_axiom) {F : Type} [Field F] [NumberField F] (w : theory_with_continuous_lub F)
include hL

theorem bound_monotone_in_divisibility_height_bound_valuation_framework {N M : ℕ+} (h : N ∣ M) : w.bound N ≤ w.bound M := by
  obtain ⟨c, rfl⟩ := h
  obtain ⟨h1, h2, -⟩ := (hL F).2.1 w N c
  obtain ⟨h3, -⟩ := (hL F).2.1 w c c
  rw [h2]
  exact le_mul_of_one_le_right (zero_le_one.trans h1) h3

theorem bound_mul_pow_two_ideal_sheaf_norm_bounds_and_valuation (N : ℕ+) (n : ℕ) : w.bound 2 ^ n * w.bound N = w.bound (2 ^ n * N) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, ih, ← ((hL F).2.1 w 2 _).2.1, pow_succ', mul_assoc]

theorem weight_norm_sum_bound {ι : Type} (S : Finset ι) (x : ι → F) {M : ℝ} (hM : 0 ≤ M)
    (hx : ∀ i ∈ S, w.norm (x i) ≤ M) : w.norm (∑ i ∈ S, x i) ≤ w.bound 2 ^ S.card * M := by
  classical
  have hb := ((hL F).2.1 w 2 2).1
  induction S using Finset.induction_on with
  | empty => simpa using ((hL F).1 w 0 0).2.2.2.1.2 rfl ▸ hM
  | insert a S ha ih =>
    rw [sum_insert ha, card_insert_of_notMem ha]
    calc w.norm (x a + ∑ i ∈ S, x i)
        ≤ w.bound 2 * max (w.norm (x a)) (w.norm (∑ i ∈ S, x i)) := ((hL F).1 w _ _).2.2.2.2
      _ ≤ w.bound 2 * (w.bound 2 ^ S.card * M) :=
          mul_le_mul_of_nonneg_left (max_le ((hx a (mem_insert_self a S)).trans
            (le_mul_of_one_le_left hM (one_le_pow₀ hb)))
            (ih fun i hi => hx i (mem_insert_of_mem hi))) (zero_le_one.trans hb)
      _ = w.bound 2 ^ (S.card + 1) * M := by ring

end Norms

theorem log_ratio_bound_ideal_sheaf_norm_bounds_and_valuation {a b B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hB : 1 ≤ B) (hab : a ≤ B * b)
    (hba : b ≤ B * a) : |-Real.log a + Real.log b| ≤ Real.log B := by
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  rcases ha.eq_or_lt with rfl | ha'
  · have : b = 0 := le_antisymm (by simpa using hba) hb
    simp [this, Real.log_nonneg hB]
  have hb' : 0 < b := by
    by_contra h
    have : b = 0 := le_antisymm (not_lt.1 h) hb
    rw [this, mul_zero] at hab
    exact absurd hab (not_le.2 ha')
  rw [abs_le]
  constructor
  · have := Real.log_le_log ha' hab
    rw [Real.log_mul hB0.ne' hb'.ne'] at this
    linarith
  · have := Real.log_le_log hb' hba
    rw [Real.log_mul hB0.ne' ha'.ne'] at this
    linarith

section chart_data_matrix_quadratic_forms
variable {k : Type} [Field k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k}

theorem affine_open_tuple_generates {U : V.X.affineOpens} {s : ℕ} {t : Fin s → V.K} (ht : valuation_structure_polynomial_separation_degree U t)
    (j : Fin s) {x : V.X} (hx : x ∈ U.1) : formally_rational_at_point x (t j) :=
  (ht (t j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) x hx

theorem ideal_sheaf_section_in_ideal {Y : V.X.IdealSheafData} {x : V.X} {f : V.K}
    (hf : f ∈ stalk_ideal_membership Y x) : formally_rational_at_point x f := by
  obtain ⟨U, hx, a, -, rfl⟩ := hf
  exact ⟨_, rfl⟩

theorem ideal_sheaf_data_section_in_ideal {Y : V.X.IdealSheafData} {U : V.X.affineOpens} {n : ℕ}
    {h : Fin n → V.K} (hh : generates_ideal_on_affine_open Y U h) {x : V.X} (hx : x ∈ U.1) (l : Fin n) :
    h l ∈ stalk_ideal_membership Y x := by
  classical
  refine (hh x hx (h l)).2 ⟨Pi.single l 1, fun i => ?_, by simp [Pi.single_apply]⟩
  by_cases hi : i = l
  · rw [hi, Pi.single_eq_same]
    exact (stalk_image_subring x).one_mem
  · rw [Pi.single_eq_of_ne hi]
    exact (stalk_image_subring x).zero_mem

theorem common_point_valuation_subring (hC : valuation_subring_stalk_existence) (hU : stalk_valuation_morphisms) {U U' : V.X.affineOpens}
    {s s' : ℕ} {t : Fin s → V.K} {t' : Fin s' → V.K} (ht : valuation_structure_polynomial_separation_degree U t)
    (ht' : valuation_structure_polynomial_separation_degree U' t') (kernel_nonzero : ∃ x, x ∈ U.1) (hne' : ∃ x, x ∈ U'.1)
    (O : ValuationSubring V.K)
    (hO : (Algebra.adjoin k (Set.range (Sum.elim t t'))).toSubring ≤ O.toSubring) :
    ∃ x ∈ U.1, x ∈ U'.1 ∧ ∀ g, formally_rational_at_point x g → g ∈ O := by
  have hsub : ∀ {r : ℕ} (u : Fin r → V.K), Set.range u ⊆ Set.range (Sum.elim t t') →
      ∀ f ∈ Algebra.adjoin k (Set.range u), f ∈ O :=
    fun u hu f hf => hO (Algebra.adjoin_mono hu hf)
  obtain ⟨x, hx, hdx⟩ := hC k V U O kernel_nonzero fun f hf =>
    hsub t (by rintro _ ⟨j, rfl⟩; exact ⟨Sum.inl j, rfl⟩) f ((ht f).1 hf)
  obtain ⟨y, hy, hdy⟩ := hC k V U' O hne' fun f hf =>
    hsub t' (by rintro _ ⟨j, rfl⟩; exact ⟨Sum.inr j, rfl⟩) f ((ht' f).1 hf)
  obtain rfl := hU k V O x y hdx hdy
  exact ⟨x, hx, hy, fun g ⟨a, ha⟩ => ha ▸ hdx.1 a⟩

theorem positive_finset_prod {x : V.X} {ι : Type} (S : Finset ι) (b : ι → V.K)
    (hb : ∀ i ∈ S, regular_and_invertible x (b i)) : regular_and_invertible x (∏ i ∈ S, b i) := by
  refine Finset.prod_induction b (regular_and_invertible x) (fun _ _ h h' => h.mul h') ?_ hb
  have h1 : formally_rational_at_point x 1 := (stalk_image_subring x).one_mem
  exact ⟨one_ne_zero, h1, by simpa using h1⟩

theorem ideal_sheaf_cross_expression (hC : valuation_subring_stalk_existence) (hU : stalk_valuation_morphisms) (hS : germ_units)
    {Y : V.X.IdealSheafData} {U U' : V.X.affineOpens} {s s' n n' : ℕ} {t : Fin s → V.K}
    {t' : Fin s' → V.K} {h : Fin n → V.K} {h' : Fin n' → V.K} (ht : valuation_structure_polynomial_separation_degree U t)
    (ht' : valuation_structure_polynomial_separation_degree U' t') (kernel_nonzero : ∃ x, x ∈ U.1) (hne' : ∃ x, x ∈ U'.1)
    (hh : generates_ideal_on_affine_open Y U h) (hh' : generates_ideal_on_affine_open Y U' h') (j : Fin n') :
    ∃ a : Fin n → V.K, (∀ l, a l ∈ Algebra.adjoin k (Set.range (Sum.elim t t'))) ∧
      h' j = ∑ l, a l * h l := by
  classical
  let R : Subring V.K := (Algebra.adjoin k (Set.range (Sum.elim t t'))).toSubring
  let N : Submodule R V.K := Submodule.span R (Set.range h)
  suffices hmem : h' j ∈ N by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hmem
    exact ⟨fun l => c l, fun l => (c l).2, by rw [← hc]; rfl⟩
  by_contra hnot
  have htop : N.colon {h' j} ≠ ⊤ := fun htop =>
    hnot (by simpa using Submodule.mem_colon_singleton.1 (htop ▸ Submodule.mem_top : (1 : R) ∈ _))
  obtain ⟨B, h_subalgebra_le, hCB⟩ := Ideal.image_subset_nonunits_valuationSubring _ htop
  obtain ⟨x, hx, hx', hxB⟩ := common_point_valuation_subring hC hU ht ht' kernel_nonzero hne' B h_subalgebra_le
  obtain ⟨c, hc, hfc⟩ := (hh x hx (h' j)).1 (ideal_sheaf_data_section_in_ideal hh' hx' j)
  choose a b hab hb hba using fun l => hS k V U x (c l) hx (hc l)
  have hR : ∀ f, (∀ y ∈ U.1, formally_rational_at_point y f) → f ∈ R := fun f hf =>
    Algebra.adjoin_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inl i, rfl⟩) ((ht f).1 hf)
  have hβ : regular_and_invertible x (∏ l, b l) := positive_finset_prod _ _ fun l _ => hb l
  have beta_norm_bound : (∏ l, b l) ∈ R := R.prod_mem fun l _ => hR _ fun y hy => (hab l y hy).2
  have h_mem_colon : (⟨_, beta_norm_bound⟩ : R) ∈ N.colon {h' j} := by
    refine Submodule.mem_colon_singleton.2 ?_
    have : (∏ l, b l) * h' j = ∑ l, ((∏ m ∈ univ.erase l, b m) * a l) * h l := by
      rw [hfc, mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [← hba l, ← prod_erase_mul _ _ (mem_univ l)]
      ring
    change (∏ l, b l) * h' j ∈ N
    rw [this]
    refine N.sum_mem fun l _ => ?_
    have h_deg : (∏ m ∈ univ.erase l, b m) * a l ∈ R :=
      R.mul_mem (R.prod_mem fun m _ => hR _ fun y hy => (hab m y hy).2) (hR _ fun y hy => (hab l y hy).1)
    exact N.smul_mem (⟨_, h_deg⟩ : R) (Submodule.subset_span ⟨l, rfl⟩)
  have hnon := hCB ⟨_, h_mem_colon, rfl⟩
  rcases (ValuationSubring.mem_nonunits_iff_or B).1 hnon with h0 | hinv
  · exact hβ.1 h0
  · exact hinv (hxB _ hβ.2.2)

end chart_data_matrix_quadratic_forms

section Values
variable {k : Type} [Field k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k} {F : Type} [Field F] [Algebra k F]

theorem valuation_additive_on_ideal (P : V.pointed_stalk_hom F) {ι : Type} (S : Finset ι) {u : ι → V.K}
    (hu : ∀ i, formally_rational_at_point P.pt (u i)) : P.gen_element_of_index_schanuel_main_existence (∑ i ∈ S, u i) = ∑ i ∈ S, P.gen_element_of_index_schanuel_main_existence (u i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, ← map_zero (algebraMap k V.K), pointed_stalk_hom.evaluation_on_constants, map_zero]
  | insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha,
      P.derivation_map_add (hu a) ((stalk_image_subring P.pt).sum_mem fun i _ => hu i), ih]

end Values

theorem uniform_ideal_bound_across_charts (hL : product_formula_axiom) (theta_in_nonunits : adjoin_element_norm_bound_valuation_wronskian_derivation_main_2) (hC : valuation_subring_stalk_existence)
    (hU : stalk_valuation_morphisms) (hS : germ_units) {k : Type} [Field k] [NumberField k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k}
    {Y : V.X.IdealSheafData} {U U' : V.X.affineOpens} {s s' n n' : ℕ} {t : Fin s → V.K}
    {t' : Fin s' → V.K} {h : Fin n → V.K} {h' : Fin n' → V.K} (ht : valuation_structure_polynomial_separation_degree U t)
    (ht' : valuation_structure_polynomial_separation_degree U' t') (kernel_nonzero : ∃ x, x ∈ U.1) (hne' : ∃ x, x ∈ U'.1)
    (hh : generates_ideal_on_affine_open Y U h) (hh' : generates_ideal_on_affine_open Y U' h') (N : ℕ+) :
    ∃ M : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F) (w : theory_with_continuous_lub F),
      P.pt ∈ U.1 → P.pt ∈ U'.1 → (∀ j, w.norm (P.gen_element_of_index_schanuel_main_existence (t j)) ≤ w.bound N) →
        (∀ j, w.norm (P.gen_element_of_index_schanuel_main_existence (t' j)) ≤ w.bound N) →
          (⨆ j, w.norm (P.gen_element_of_index_schanuel_main_existence (h' j))) ≤ w.bound M * ⨆ l, w.norm (P.gen_element_of_index_schanuel_main_existence (h l)) := by
  choose a ha hsum using ideal_sheaf_cross_expression hC hU hS ht ht' kernel_nonzero hne' hh hh'
  choose commutator_N_a_j norm_eq_a using fun j l => theta_in_nonunits k V _ (Sum.elim t t') (a j l) (ha j l) N
  refine ⟨2 ^ n * ∏ j, ∏ l, commutator_N_a_j j l, fun F _ _ _ P w hP hP' hb hb' => ?_⟩
  have analyticity_hyp := (hL F).1 w
  have hreg : ∀ i, formally_rational_at_point P.pt (Sum.elim t t' i) := by
    rintro (i | i)
    · exact affine_open_tuple_generates ht i hP
    · exact affine_open_tuple_generates ht' i hP'
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ i, w.norm (P.gen_element_of_index_schanuel_main_existence (Sum.elim t t' i)) ≤ w.bound N := by
    rintro (i | i)
    · exact hb i
    · exact hb' i
  have formally_rational : ∀ l, formally_rational_at_point P.pt (h l) := fun l =>
    ideal_sheaf_section_in_ideal (ideal_sheaf_data_section_in_ideal hh hP l)
  set S := ⨆ l, w.norm (P.gen_element_of_index_schanuel_main_existence (h l))
  have hS0 : 0 ≤ S := Real.iSup_nonneg fun l => (analyticity_hyp _ 0).2.2.1
  have hle : ∀ l, w.norm (P.gen_element_of_index_schanuel_main_existence (h l)) ≤ S := fun l =>
    le_ciSup (Set.finite_range fun l => w.norm (P.gen_element_of_index_schanuel_main_existence (h l))).bddAbove l
  have hM1 := ((hL F).2.1 w (∏ j, ∏ l, commutator_N_a_j j l) 1).1
  refine Real.iSup_le (fun j => ?_) (mul_nonneg (zero_le_one.trans ((hL F).2.1 w _ 1).1) hS0)
  rw [hsum j, valuation_additive_on_ideal P _ fun l => (stalk_image_subring P.pt).mul_mem (norm_eq_a j l F P w hreg homogeneous_poly_eval_bound_galois_valuation_analytic_structure).1 (formally_rational l),
    ← bound_mul_pow_two_ideal_sheaf_norm_bounds_and_valuation hL, mul_assoc]
  have := weight_norm_sum_bound hL w univ (fun l => P.gen_element_of_index_schanuel_main_existence (a j l * h l))
    (mul_nonneg (zero_le_one.trans hM1) hS0) fun l _ => by
      rw [P.evaluation_multiplicative_quadratic_form_evaluation_properties (norm_eq_a j l F P w hreg homogeneous_poly_eval_bound_galois_valuation_analytic_structure).1 (formally_rational l), (analyticity_hyp _ _).1]
      refine mul_le_mul ((norm_eq_a j l F P w hreg homogeneous_poly_eval_bound_galois_valuation_analytic_structure).2.trans (bound_monotone_in_divisibility_height_bound_valuation_framework hL w ?_)) (hle l)
        (analyticity_hyp _ 0).2.2.1 (zero_le_one.trans hM1)
      exact (dvd_prod_of_mem (fun l => commutator_N_a_j j l) (mem_univ l)).trans
        (dvd_prod_of_mem (fun j => ∏ l, commutator_N_a_j j l) (mem_univ j))
  simpa using this

end taylor_coefficient_norm_bounds

open taylor_coefficient_norm_bounds in
theorem main_result_17 : taylor_coefficient_norm_bounds := by
  intro hL h_extra_32 theta_in_nonunits symplectic_faithful k _ _ V Y
  obtain ⟨q, s, 𝒜, kernel_nonzero, -⟩ := h_extra_32 k V Empty Empty.elim
  choose n₀ g hg₀ hgen using fun i => (symplectic_faithful k V Y).2 (𝒜.U i)
  clear hg₀
  let H : Fin (q + 1) → Fin (∑ i, n₀ i) → V.K := fun i l => g i l
  have hH : ∀ i, generates_ideal_on_affine_open Y (𝒜.U i) (H i) := fun i =>
    hgen i _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
  have h_w_lt_one := fun (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F) (w : theory_with_continuous_lub F) =>
    height_norm_convergence_estimate.exists_cover_index 𝒜 P (𝒜.covers P.pt) w
  refine ⟨fun F _ _ _ P w => -Real.log (⨆ l, w.norm (P.gen_element_of_index_schanuel_main_existence (H (h_w_lt_one F P w).choose l))),
    fun x => ?_⟩
  obtain ⟨i₀, hx⟩ := 𝒜.covers x
  refine ⟨𝒜.U i₀, _, H i₀, s, 𝒜.t i₀, hx, hH i₀, 𝒜.psi_eval_dense_set_cover_map i₀, fun N => ?_⟩
  choose M hM using fun i => uniform_ideal_bound_across_charts hL theta_in_nonunits valuation_subring_stalk_existence_trivial valuation_subring_separation_valuation_wronskian_derivation_main
    holds_valuation_wronskian_derivation_main (𝒜.psi_eval_dense_set_cover_map i₀) (𝒜.psi_eval_dense_set_cover_map i) (kernel_nonzero i₀) (kernel_nonzero i) (hH i₀) (hH i) N
  choose M' hM' using fun i => uniform_ideal_bound_across_charts hL theta_in_nonunits valuation_subring_stalk_existence_trivial valuation_subring_separation_valuation_wronskian_derivation_main
    holds_valuation_wronskian_derivation_main (𝒜.psi_eval_dense_set_cover_map i) (𝒜.psi_eval_dense_set_cover_map i₀) (kernel_nonzero i) (kernel_nonzero i₀) (hH i) (hH i₀) N
  refine ⟨∏ i, M i * M' i, fun F _ _ _ P w hP _ homogeneous_poly_eval_bound_galois_valuation_analytic_structure => ?_⟩
  obtain ⟨hc, h_choose_spec_2⟩ := (h_w_lt_one F P w).choose_spec
  set c := (h_w_lt_one F P w).choose
  have tensor_norm_bound : ∀ j, w.norm (P.gen_element_of_index_schanuel_main_existence (𝒜.t c j)) ≤ w.bound N :=
    h_choose_spec_2 i₀ hP _ ((hL F).2.1 w N 1).1 homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  have analyticity_hyp := (hL F).1 w
  have hdvd : ∀ {m : ℕ+}, m ∣ M c * M' c → w.bound m ≤ w.bound (∏ i, M i * M' i) := fun hm =>
    bound_monotone_in_divisibility_height_bound_valuation_framework hL w (hm.trans (dvd_prod_of_mem (fun i => M i * M' i) (mem_univ c)))
  have h₁ := hM c F P w hP hc homogeneous_poly_eval_bound_galois_valuation_analytic_structure tensor_norm_bound
  have h₂ := hM' c F P w hc hP tensor_norm_bound homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  refine log_ratio_bound_ideal_sheaf_norm_bounds_and_valuation (Real.iSup_nonneg fun l => (analyticity_hyp _ 0).2.2.1)
    (Real.iSup_nonneg fun l => (analyticity_hyp _ 0).2.2.1) ((hL F).2.1 w _ 1).1 ?_ ?_
  · exact h₁.trans (mul_le_mul_of_nonneg_right (hdvd (dvd_mul_right _ _))
      (Real.iSup_nonneg fun l => (analyticity_hyp _ 0).2.2.1))
  · exact h₂.trans (mul_le_mul_of_nonneg_right (hdvd (dvd_mul_left _ _))
      (Real.iSup_nonneg fun l => (analyticity_hyp _ 0).2.2.1))

end bounded_height_framework.distance_completeness.geometric_height_bound_statements
