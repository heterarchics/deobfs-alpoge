module
public import Proofs.dual_height_implication
public import Proofs.algebraic_dependence_valuation
public import Proofs.transcendental_embedding_extension
public import Proofs.residue_map_valuation
public import Proofs.algebraic_independence_valuation_2
public import Proofs.valuation_residue_lift

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems.residue_map_valuation_subring
open Dual IsLocalRing
open scoped NNReal

section modular_ring_type
variable {Φ : Type} [Field Φ] (w : Valuation Φ ℝ≥0)

private theorem residue_eq_residueSubring_of_le_one {x : Φ} (h : w x ≤ 1) : residue_map_dual_number_valuation w x = residue w.valuationSubring ⟨x, h⟩ := dif_pos h

private theorem residue_eq_zero_of_gt_one {x : Φ} (h : ¬w x ≤ 1) : residue_map_dual_number_valuation w x = 0 := dif_neg h

private theorem residue_eq_zero_iff_lt_one {x : Φ} (h : w x ≤ 1) : residue_map_dual_number_valuation w x = 0 ↔ w x < 1 := by
  rw [residue_eq_residueSubring_of_le_one w h, residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]

private theorem residue_zero_residue_map_valuation_subring_2 : residue_map_dual_number_valuation w 0 = 0 := (residue_eq_zero_iff_lt_one w (by simp)).2 (by simp)

private theorem residue_one : residue_map_dual_number_valuation w 1 = 1 := by
  rw [residue_eq_residueSubring_of_le_one w (by simp)]
  exact map_one (residue w.valuationSubring)

private theorem residue_add {x y : Φ} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    residue_map_dual_number_valuation w (x + y) = residue_map_dual_number_valuation w x + residue_map_dual_number_valuation w y := by
  rw [residue_eq_residueSubring_of_le_one w hx, residue_eq_residueSubring_of_le_one w hy, residue_eq_residueSubring_of_le_one w ((w.map_add x y).trans (max_le hx hy))]
  exact map_add (residue w.valuationSubring) ⟨x, hx⟩ ⟨y, hy⟩

private theorem residue_mul_residue_map_valuation_subring_2 {x y : Φ} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    residue_map_dual_number_valuation w (x * y) = residue_map_dual_number_valuation w x * residue_map_dual_number_valuation w y := by
  rw [residue_eq_residueSubring_of_le_one w hx, residue_eq_residueSubring_of_le_one w hy, residue_eq_residueSubring_of_le_one w ((w.map_mul x y).trans_le (mul_le_one' hx hy))]
  exact map_mul (residue w.valuationSubring) ⟨x, hx⟩ ⟨y, hy⟩

private theorem residue_neg {x : Φ} (hx : w x ≤ 1) : residue_map_dual_number_valuation w (-x) = -residue_map_dual_number_valuation w x := by
  rw [residue_eq_residueSubring_of_le_one w hx, residue_eq_residueSubring_of_le_one w (by rwa [Valuation.map_neg])]
  exact map_neg (residue w.valuationSubring) ⟨x, hx⟩

private theorem residue_eq_iff {x y : Φ} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    residue_map_dual_number_valuation w x = residue_map_dual_number_valuation w y ↔ w (x - y) < 1 := by
  have hxy : w (x - y) ≤ 1 := (w.map_sub x y).trans (max_le hx hy)
  rw [← residue_eq_zero_iff_lt_one w hxy, sub_eq_add_neg, residue_add w hx (by rwa [Valuation.map_neg]), residue_neg w hy,
    ← sub_eq_add_neg, sub_eq_zero]

private theorem residue_mem_image {S : Set Φ} {x : Φ} (hx : x ∈ S) : residue_map_dual_number_valuation w x ∈ residue_subfield_closure w S := by
  by_cases h : w x ≤ 1
  · exact Subfield.subset_closure ⟨x, ⟨hx, h⟩, rfl⟩
  · rw [residue_eq_zero_of_gt_one w h]
    exact zero_mem _

end modular_ring_type

section Map
variable {F Φ : Type} [Field F] [Field Φ] (v : Valuation F ℝ≥0) (w : Valuation Φ ℝ≥0) (l : F →+* Φ)
  (hl : ∀ x, w (l x) = v x)

def valuation_subring_ring_hom_residue_map_valuation_subring_2 : v.valuationSubring →+* w.valuationSubring where
  toFun x := ⟨l x.1, show w (l x.1) ≤ 1 by rw [hl]; exact x.2⟩
  map_one' := Subtype.ext (map_one l)
  map_mul' x y := Subtype.ext (map_mul l x.1 y.1)
  map_zero' := Subtype.ext (map_zero l)
  map_add' x y := Subtype.ext (map_add l x.1 y.1)

instance : IsLocalHom (valuation_subring_ring_hom_residue_map_valuation_subring_2 v w l hl) := ⟨fun x hx => by
  by_contra h
  have h1 : x ∈ maximalIdeal v.valuationSubring := (mem_maximalIdeal x).2 h
  rw [Valuation.mem_maximalIdeal_iff] at h1
  have h2 : valuation_subring_ring_hom_residue_map_valuation_subring_2 v w l hl x ∈ maximalIdeal w.valuationSubring := by
    rw [Valuation.mem_maximalIdeal_iff]
    show w (l x.1) < 1
    rw [hl]
    exact h1
  exact (mem_maximalIdeal _).1 h2 hx⟩

def residue_field_map_residue_map_valuation_subring_2 : ResidueField v.valuationSubring →+* ResidueField w.valuationSubring :=
  ResidueField.map (valuation_subring_ring_hom_residue_map_valuation_subring_2 v w l hl)

private theorem residue_field_map_commutes (x : F) : residue_field_map_residue_map_valuation_subring_2 v w l hl (residue_map_dual_number_valuation v x) = residue_map_dual_number_valuation w (l x) := by
  by_cases h : v x ≤ 1
  · rw [residue_eq_residueSubring_of_le_one v h, residue_eq_residueSubring_of_le_one w (show w (l x) ≤ 1 by rw [hl]; exact h), residue_field_map_residue_map_valuation_subring_2,
      ResidueField.map_residue]
    rfl
  · rw [residue_eq_zero_of_gt_one v h, residue_eq_zero_of_gt_one w (by rwa [hl]), map_zero]

end Map

theorem algebraic_dependence_implies_implication_chain (eventually_near_zero : residue_lift_subfield_preimage) : implication_chain_with_free_ring := by
  intro facts hPL hFG h_norm_bound_6 h_ring h_main_20 hLP F Φ _ _ _ _ a b c s w g hab hw h_generic h_param_27 h_remaining_14 submodule_bounded_integer_generator
  classical
  obtain ⟨domain_equiv_transfer, last_component_4⟩ := h_param_27
  obtain ⟨theta_shifted_by_characteristic, h_continuous_6⟩ := h_remaining_14
  have h_w_bound_6 : ∀ j, w (a (domain_equiv_transfer j)) ≤ 1 := fun j => last_component_4.frame.mem j
  have h_weight_bound_12 : ∀ j, w (c (theta_shifted_by_characteristic j)) ≤ 1 := fun j => h_continuous_6.frame.mem j
  set K := residue_subfield_closure w (Set.range (b : F →+* Φ)) with hK
  have hind : AlgebraicIndependent K (residue_map_dual_number_valuation w ∘ a ∘ domain_equiv_transfer) :=
    (algebraic_independence_residue_equiv_main F Φ b w g (a ∘ domain_equiv_transfer) h_w_bound_6).mp ((h_norm_bound_6 F F Φ a b s w hw h_generic).2.1 g domain_equiv_transfer last_component_4.gauss_norm)
  have not_indep_x : ¬AlgebraicIndependent K (residue_map_dual_number_valuation w ∘ c ∘ theta_shifted_by_characteristic) := fun h =>
    submodule_bounded_integer_generator (hFG F F Φ c b s w hw g theta_shifted_by_characteristic ⟨theta_shifted_by_characteristic, h_continuous_6⟩ ((algebraic_independence_residue_equiv_main F Φ b w g (c ∘ theta_shifted_by_characteristic) h_weight_bound_12).mpr h))
  obtain ⟨κ', i, residue_map_witness, subring_pred, hclosed, pred_trace⟩ := dependent_family_subfield_existence_residue_map_valuation_subring_2_3 _ K g _ _ hind not_indep_x
  have h_residue_in_kappa : ∀ f, w (c f) ≤ 1 → residue_map_dual_number_valuation w (c f) ∈ κ' := fun f hf =>
    hclosed _ (algebraic_intermediate_field_containment (Subfield.closure_le.mpr subring_pred) (eventually_near_zero F Φ c s w g theta_shifted_by_characteristic h_continuous_6 f hf))
  obtain ⟨Ω, _, _, _, w₀, l, S, hw₀, hl, hres, hS⟩ :=
    valuation_extension_to_alg_closed_conclusion facts.dual_valuation_extension_dual_height_bound_instances facts.dual_frame_valuation_extension_dual_height_bound_instances Φ s w hw
  have hl' : ∀ x, w₀ (l x) = w x := fun x => DFunLike.congr_fun hl x
  set θ := residue_field_map_residue_map_valuation_subring_2 w w₀ (l : Φ →+* Ω) hl' with h_theta_def
  have hθ : ∀ x, θ (residue_map_dual_number_valuation w x) = residue_map_dual_number_valuation w₀ (l x) := residue_field_map_commutes w w₀ (l : Φ →+* Ω) hl'
  have hS1 : w₀ S ≤ 1 := by
    have h := hS (MvPolynomial.X 0)
    simp [MvPolynomial.support_X] at h
    exact h.le
  have h_transcendental : Transcendental (residue_subfield_closure w₀ (Set.range (l : Φ →+* Ω))) (residue_map_dual_number_valuation w₀ S) :=
    algebraicIndependent_unique_type_iff.mp
      ((algebraic_independence_residue_equiv_main Φ Ω l w₀ 1 ![S] (fun j => by rw [Subsingleton.elim j 0]; exact hS1)).mp hS)
  have h_theta_le : θ.fieldRange ≤ residue_subfield_closure w₀ (Set.range (l : Φ →+* Ω)) := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨x, rfl⟩ := residue_surjective z
    have hx : residue w.valuationSubring x = residue_map_dual_number_valuation w x := (residue_eq_residueSubring_of_le_one w x.2).symm
    rw [hx, hθ]
    exact residue_mem_image w₀ ⟨(x : Φ), rfl⟩
  have transcendental_theta : Transcendental θ.fieldRange (residue_map_dual_number_valuation w₀ S) := fun h => h_transcendental (algebraic_intermediate_field_containment h_theta_le h)
  haveI := hres
  obtain ⟨ι, transcendental_extension, iota_algebra_map⟩ := transcendental_extension_property_holds _ _ κ' (residue_map_dual_number_valuation w (a (domain_equiv_transfer i))) θ (residue_map_dual_number_valuation w₀ S) pred_trace transcendental_theta
  have residue_map_compat_2 : ∀ x, residue_map_dual_number_valuation w x ∈ κ' → ι (residue_map_dual_number_valuation w x) = residue_map_dual_number_valuation w₀ (l x) := fun x hx => by
    rw [transcendental_extension _ hx, hθ]
  have residue_map_compat : ∀ e, ι (residue_map_dual_number_valuation w (b e)) = residue_map_dual_number_valuation w₀ (l (b e)) := fun e =>
    residue_map_compat_2 _ (residue_map_witness (residue_mem_image w ⟨e, rfl⟩))
  let ιF : (edge_point w a).valuationSubring →+* ResidueField w₀.valuationSubring :=
    ι.comp ((residue w.valuationSubring).comp (valuation_subring_ring_hom_residue_map_valuation_subring_2 (edge_point w a) w (a : F →+* Φ) fun _ => rfl))
  have mem_adjoin : ∀ x : (edge_point w a).valuationSubring, w (a x) ≤ 1 := fun x => x.2
  have h_finite_dim_8 : ∀ x : (edge_point w a).valuationSubring, ιF x = ι (residue_map_dual_number_valuation w (a x)) := fun x => by
    show ι (residue _ _) = _
    rw [residue_eq_residueSubring_of_le_one w (mem_adjoin x)]
    rfl
  obtain ⟨a', obtain_witness_7, h_lp_result⟩ := hLP F s (edge_point w a) g Ω w₀ ιF ⟨domain_equiv_transfer, last_component_4⟩ hw₀
    (fun x => by rw [h_finite_dim_8, map_eq_zero_iff ι ι.injective]; exact residue_eq_zero_iff_lt_one w (mem_adjoin x))
    (fun q h h' => by
      rw [h_finite_dim_8]
      show ι (residue_map_dual_number_valuation w (a (algebraMap dual_algebraic_closure_Q F q))) = _
      rw [a.commutes, ← b.commutes, residue_map_compat, b.commutes, l.commutes,
        residue_eq_residueSubring_of_le_one w₀ (h' : w₀ (algebraMap dual_algebraic_closure_Q Ω q) ≤ 1)])
  have h_w_congr : ∀ x, w₀ (a' x) = w (a x) := fun x => DFunLike.congr_fun obtain_witness_7 x
  have h_residue_map_eq : ∀ x, w (a x) ≤ 1 → residue_map_dual_number_valuation w₀ (a' x) = ι (residue_map_dual_number_valuation w (a x)) := fun x hx => by
    have hx' : w₀ (a' x) ≤ 1 := by rw [h_w_congr]; exact hx
    rw [residue_eq_residueSubring_of_le_one w₀ hx', ← h_lp_result x hx hx']
    exact h_finite_dim_8 ⟨x, hx⟩
  let lb : F →+* Ω := ((l.comp b : F →ₐ[dual_algebraic_closure_Q] Ω) : F →+* Ω)
  have h_k_le_comap : K ≤ (residue_subfield_closure w₀ (Set.range lb)).comap ι := Subfield.closure_le.mpr (by
    rintro _ ⟨x, ⟨⟨e, rfl⟩, -⟩, rfl⟩
    show ι (residue_map_dual_number_valuation w (b e)) ∈ residue_subfield_closure w₀ (Set.range lb)
    rw [residue_map_compat]
    exact residue_mem_image w₀ ⟨e, rfl⟩)
  have h_good_structure_bound : residue_subfield_closure w₀ (Set.range lb) ≤ K.map ι := Subfield.closure_le.mpr (by
    rintro _ ⟨y, ⟨⟨e, rfl⟩, -⟩, rfl⟩
    exact ⟨residue_map_dual_number_valuation w (b e), residue_mem_image w ⟨e, rfl⟩, residue_map_compat e⟩)
  let exponential_growth_bound_height_bound_thue_siegel : K →+* residue_subfield_closure w₀ (Set.range lb) :=
    { toFun := fun k => ⟨ι k, h_k_le_comap k.2⟩, map_one' := Subtype.ext (map_one ι),
      map_mul' := fun x y => Subtype.ext (map_mul ι x.1 y.1), map_zero' := Subtype.ext (map_zero ι),
      map_add' := fun x y => Subtype.ext (map_add ι x.1 y.1) }
  have hfK : Function.Surjective exponential_growth_bound_height_bound_thue_siegel := fun y => by
    obtain ⟨k, hk, aeval_eqns_zero⟩ := h_good_structure_bound y.2
    exact ⟨⟨k, hk⟩, Subtype.ext aeval_eqns_zero⟩
  have h_residue_eq : residue_map_dual_number_valuation w₀ ∘ a' ∘ domain_equiv_transfer = ι ∘ (residue_map_dual_number_valuation w ∘ a ∘ domain_equiv_transfer) := funext fun j => h_residue_map_eq _ (h_w_bound_6 j)
  have h_g_lt_exp_add_one : approximation_property_comap (l.comp b) w₀ (a' ∘ domain_equiv_transfer) := by
    refine (algebraic_independence_residue_equiv_main F Ω lb w₀ g (a' ∘ domain_equiv_transfer) (fun j => (h_w_congr _).trans_le (h_w_bound_6 j))).mpr ?_
    rw [h_residue_eq]
    exact hind.ringHom_of_comp_eq exponential_growth_bound_height_bound_thue_siegel ι hfK ι.injective (RingHom.ext fun _ => rfl)
  have h_trivializing_tuple : exists_trivializing_tuple s g (edge_point w₀ a') := by rw [obtain_witness_7]; exact ⟨domain_equiv_transfer, last_component_4⟩
  have h_indep_pair_10 : independent_pair_structure s w₀ a' (l.comp b) := hFG F F Ω a' (l.comp b) s w₀ hw₀ g domain_equiv_transfer h_trivializing_tuple h_g_lt_exp_add_one
  have hdisj : preserves_linear_independence_valuation_independence_main_theorems a' (l.comp b) := (h_norm_bound_6 F F Ω a' (l.comp b) s w₀ hw₀ h_indep_pair_10).2.2 g h_trivializing_tuple
  obtain ⟨l', hl'a, disjointness_result⟩ := ((hPL F F).2 Ω a' (l.comp b)).2.2 Φ a b hab hdisj
  have hla : ∀ x, l' (a x) = a' x := fun x => DFunLike.congr_fun hl'a x
  have hlb : ∀ x, l' (b x) = l (b x) := fun x => DFunLike.congr_fun disjointness_result x
  have hw' : valuation_extends_value_group s (edge_point w₀ l') :=
    ⟨fun q => by show w₀ (l' _) = _; rw [l'.commutes]; exact hw₀.1 q, fun x => hw₀.2 (l' x)⟩
  have h_independent_pair_5 : independent_pair_structure s (edge_point w₀ l') a b := by
    intro n x hx e
    have h1 := h_indep_pair_10 n x (fun q => by rw [← hla]; exact hx q) e
    show w₀ (l' (∑ i, a (x i) * b (e i))) = Finset.univ.sup fun i => w₀ (l' (b (e i)))
    simp only [map_sum, map_mul, hla, hlb]
    exact h1
  have h_edge_point_eq : edge_point w₀ l' = w := h_main_20 F F Φ a b s w hw g (edge_point w₀ l') hw' hab ⟨domain_equiv_transfer, last_component_4⟩ h_generic h_independent_pair_5
    (Valuation.ext fun x => by show w₀ (l' (a x)) = w (a x); rw [hla]; exact h_w_congr x)
    (Valuation.ext fun x => by show w₀ (l' (b x)) = w (b x); rw [hlb]; exact hl' (b x))
  have h_w0_congr : ∀ y, w₀ (l' y) = w y := fun y => DFunLike.congr_fun h_edge_point_eq y
  obtain ⟨hfr, -⟩ := h_ring F F Φ a b s w hw g hab ⟨domain_equiv_transfer, last_component_4⟩ h_generic
  have hgen : ∀ y ∈ Subring.closure ((a : F → Φ) '' {x | w (a x) ≤ 1} ∪ (b : F → Φ) '' {x | w (b x) ≤ 1}),
      w y ≤ 1 ∧ residue_map_dual_number_valuation w₀ (l' y) = ι (residue_map_dual_number_valuation w y) := by
    intro y hy
    induction hy using Subring.closure_induction with
    | mem y hy =>
      rcases hy with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · exact ⟨hx, by rw [hla]; exact h_residue_map_eq x hx⟩
      · exact ⟨hx, by rw [hlb, residue_map_compat]⟩
    | zero => exact ⟨by simp, by rw [map_zero, residue_zero_residue_map_valuation_subring_2 w₀, residue_zero_residue_map_valuation_subring_2 w, map_zero]⟩
    | one => exact ⟨by simp, by rw [map_one, residue_one w₀, residue_one w, map_one]⟩
    | add y z _ _ hy hz =>
      exact ⟨(w.map_add y z).trans (max_le hy.1 hz.1), by
        rw [map_add, residue_add w₀ ((h_w0_congr y).trans_le hy.1) ((h_w0_congr z).trans_le hz.1), residue_add w hy.1 hz.1,
          map_add, hy.2, hz.2]⟩
    | neg y _ hy =>
      exact ⟨by rw [Valuation.map_neg]; exact hy.1, by
        rw [map_neg, residue_neg w₀ ((h_w0_congr y).trans_le hy.1), residue_neg w hy.1, map_neg, hy.2]⟩
    | mul y z _ _ hy hz =>
      exact ⟨(w.map_mul y z).trans_le (mul_le_one' hy.1 hz.1), by
        rw [map_mul, residue_mul_residue_map_valuation_subring_2 w₀ ((h_w0_congr y).trans_le hy.1) ((h_w0_congr z).trans_le hz.1), residue_mul_residue_map_valuation_subring_2 w hy.1 hz.1,
          map_mul, hy.2, hz.2]⟩
  have hint : ∀ y, w y ≤ 1 → residue_map_dual_number_valuation w₀ (l' y) = ι (residue_map_dual_number_valuation w y) := by
    intro y hy
    obtain ⟨n, hn, d, hd, moller_column_decomposition, h_directed⟩ := hfr y (Set.mem_univ y) hy
    have hn' := hgen n hn
    have hd' := hgen d hd
    have h_det_ne_zero_17 : ι (residue_map_dual_number_valuation w d) ≠ 0 := by
      rw [Ne, map_eq_zero_iff ι ι.injective, residue_eq_zero_iff_lt_one w hd'.1, moller_column_decomposition]
      exact lt_irrefl 1
    have h1 : residue_map_dual_number_valuation w₀ (l' y) * ι (residue_map_dual_number_valuation w d) = ι (residue_map_dual_number_valuation w y) * ι (residue_map_dual_number_valuation w d) := by
      calc residue_map_dual_number_valuation w₀ (l' y) * ι (residue_map_dual_number_valuation w d) = residue_map_dual_number_valuation w₀ (l' y) * residue_map_dual_number_valuation w₀ (l' d) := by rw [hd'.2]
        _ = residue_map_dual_number_valuation w₀ (l' (y * d)) := by
          rw [map_mul, residue_mul_residue_map_valuation_subring_2 w₀ ((h_w0_congr y).trans_le hy) ((h_w0_congr d).trans_le hd'.1)]
        _ = ι (residue_map_dual_number_valuation w (y * d)) := by rw [h_directed]; exact hn'.2
        _ = ι (residue_map_dual_number_valuation w y) * ι (residue_map_dual_number_valuation w d) := by rw [residue_mul_residue_map_valuation_subring_2 w hy hd'.1, map_mul]
    exact mul_right_cancel₀ h_det_ne_zero_17 h1
  have hcong : ∀ f, w (c f) ≤ 1 → w₀ (l' (c f) - l (c f)) < 1 := fun f hf => by
    rw [← residue_eq_iff w₀ ((h_w0_congr _).trans_le hf) ((hl' _).trans_le hf), hint _ hf, residue_map_compat_2 _ (h_residue_in_kappa f hf)]
  refine ⟨Ω, inferInstance, inferInstance, w₀, l, l', hw₀, hl, h_edge_point_eq, disjointness_result, hcong, domain_equiv_transfer i, ?_⟩
  refine (algebraic_independence_residue_equiv_main F Ω ((l.comp a : F →ₐ[dual_algebraic_closure_Q] Ω) : F →+* Ω) w₀ 1 ![l' (a (domain_equiv_transfer i))]
    (fun j => by rw [Subsingleton.elim j 0]; exact (h_w0_congr _).trans_le (h_w_bound_6 i))).mpr ?_
  refine algebraicIndependent_unique_type_iff.mpr ?_
  show Transcendental _ (residue_map_dual_number_valuation w₀ (l' (a (domain_equiv_transfer i))))
  rw [hint _ (h_w_bound_6 i), iota_algebra_map]
  exact fun h => h_transcendental (algebraic_intermediate_field_containment
    (Subfield.closure_mono (Set.image_mono (by rintro y ⟨⟨x, hx⟩, hy⟩; exact ⟨⟨a x, hx⟩, hy⟩))) h)

end bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems.residue_map_valuation_subring

namespace bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems

public theorem public_main_result_valuation_independence_main_theorems_3 : implication_chain_with_free_ring := residue_map_valuation_subring.algebraic_dependence_implies_implication_chain residue_map_valuation_subring.algebraic_dependence_under_valuation_proof

end bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems
