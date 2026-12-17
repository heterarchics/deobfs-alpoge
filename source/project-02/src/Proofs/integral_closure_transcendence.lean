import Proofs.valuation_subring_extension_2
import Proofs.valuation_patching_existence

namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_structure_existence
open valuation_derivation_degree.V IsLocalRing Module Polynomial
open scoped Classical
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {m : ℕ} {Q : Fin m → place_type_measure_minkowski_constructions K L}
  {d : Derivation K L L} {C : valuation_finsupp_type K L} {f η : L} {n : ℕ} {e : Fin n → L}

theorem existence_data_structure.sqrt_eight_lambda_eta (H : existence_data_structure W Q d C f η) : Transcendental K f := H.chain_from_atTop_convergence.elim fun ν _ => ν.tr

theorem extend_submodule_self {R : Subring K} (e : Fin n → L) (i : Fin n) : span_over_subring R e (e i) :=
  ⟨Pi.single i 1, fun j => by rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _], by
    simp [Pi.single_apply]⟩

variable [IsAlgClosed K] [transcendence_cone_data K L]

theorem existence_data_structure.mem_R_iff_zero (H : existence_data_structure W Q d C f η) (y : L) :
    η * y ∈ bounded_element_submodule (16 • (C + ∑ j, scaled_y0 (Q j))) ↔ y ∈ bounded_element_submodule (2 • (monomial_weight K f)⁻) := by
  rcases eq_or_ne y 0 with rfl | residual_vector
  · simp
  · rw [mem_divisor_module_iff residual_vector, mem_divisor_module_iff (mul_ne_zero H.ne residual_vector), p_adic_val_times_p_pow_m H.ne residual_vector, ← H.div, add_comm (monomial_weight K η) (monomial_weight K y), add_assoc]

theorem quadratic_to_bilinear_apply {P : place_type_measure_minkowski_constructions K L} (hP : P.1 f ≤ 1) : (2 • (monomial_weight K f)⁻) P = 0 := by
  have := (P.valuation_le_one_implies_int_val_nonneg f).2 hP
  rw [← valuation_of_element] at this
  simp [negPart_def, this]

theorem existence_data_structure.chain_polynomial (H : existence_data_structure W Q d C f η) : monic_root_nondeg_deriv W d 16 (C + ∑ j, scaled_y0 (Q j)) f η :=
  ⟨H.unit, fun P hP => by
    rw [eq_neg_iff_add_eq_zero, ← valuation_of_element, ← Finsupp.add_apply, H.div, quadratic_to_bilinear_apply hP]⟩

variable [CharZero K] (h : has_generate_property) (hW : ∀ q : ℚ, (q : K) ∈ W)
include h hW

theorem valuation_ring_membership_from_ideal (tr : Transcendental K f) {x : L} (hx : x ∈ bounded_element_submodule (2 • (monomial_weight K f)⁻))
    (hV : ∀ V ∈ relevant_valuations_set W f, x ∈ V.V) : x ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f := by
  obtain ⟨-, -, -, a, b, -⟩ := h.closure K L W hW f tr
  refine (b x).2 ⟨(a x).2 fun P hP => ?_, hV⟩
  have := mem_bounded_iff_valuation_bound.1 hx P
  rwa [quadratic_to_bilinear_apply hP] at this

theorem existence_data_structure.ring_eq_localization (H : existence_data_structure W Q d C f η) (hs : ∀ y, span_over_subring W.toSubring e y ↔
    y ∈ bounded_element_submodule (16 • (C + ∑ j, scaled_y0 (Q j))) ∧ ∀ V ∈ relevant_valuations_set W f, y / η ∈ V.V) :
    gen W.toSubring (Set.range fun i => e i / η) = integral_closure_gen_valuation_ring_axioms W.toSubring f := by
  obtain ⟨ν, -, deg⟩ := H.chain_from_atTop_convergence
  refine le_antisymm (gen_le_iff.2 ⟨fun a ha => gen_le _ _ (algebra_map_mem_gen ha), ?_⟩)
    ((h.generate K L W hW f m Q ν deg).trans (gen_le_iff.2 ⟨fun a ha => algebra_map_mem_gen ha, fun x hx => ?_⟩))
  · rintro _ ⟨i, rfl⟩
    obtain ⟨a, b⟩ := (hs _).1 (extend_submodule_self e i)
    exact valuation_ring_membership_from_ideal h hW ν.tr ((H.mem_R_iff_zero _).1 (by rwa [mul_div_cancel₀ _ H.ne])) b
  · obtain ⟨a, ha, c⟩ := (hs (η * x)).2 ⟨(H.mem_R_iff_zero x).2 hx.1, by
      rw [mul_div_cancel_left₀ _ H.ne]; exact hx.2⟩
    have : x = ∑ i, algebraMap K L (a i) * (e i / η) := by
      rw [← mul_div_cancel_left₀ x H.ne, c, Finset.sum_div]
      simp only [Algebra.smul_def, mul_div_assoc]
    rw [this]
    exact sum_mem fun i _ => mul_mem (algebra_map_mem_gen (ha i)) (mem_gen_of_mem_set ⟨i, rfl⟩)

theorem normal_form (tr : Transcendental K f) {s : Set L} (hs : gen W.toSubring s = integral_closure_gen_valuation_ring_axioms W.toSubring f) :
    integral_closure_gen_valuation_ring_axioms (⊤ : Subring K) f ≤ gen (⊤ : Subring K) s := fun x hx => by
  obtain ⟨fin, -, -, -, b, -⟩ := h.closure K L W hW f tr
  have : ∀ V : lifted_valuation L W, ∃ a ∈ W, a ≠ 0 ∧ algebraMap K L a * x ∈ V.V := fun V => by
    by_cases c : x ∈ V.V
    · exact ⟨1, one_mem _, one_ne_zero, by simpa using c⟩
    obtain ⟨a, ha⟩ := ((h.basic K L W hW).2.2.1 V).2.1 x
    have le_add_dup : a ∉ W := by rwa [← V.above, ← V.V.valuation_le_one_iff, ← ha, V.V.valuation_le_one_iff]
    have a0 : a ≠ 0 := fun z => le_add_dup (z ▸ zero_mem _)
    refine ⟨a⁻¹, (W.mem_or_inv_mem a).resolve_left le_add_dup, inv_ne_zero a0, (V.V.valuation_le_one_iff _).1 ?_⟩
    rw [map_mul, ha, ← map_mul, ← map_mul, inv_mul_cancel₀ a0]
    simp
  choose a scaled_height a0 ha using this
  have p0 : ∏ V ∈ fin.toFinset, a V ≠ 0 := Finset.prod_ne_zero_iff.2 fun V _ => a0 V
  have : algebraMap K L (∏ V ∈ fin.toFinset, a V) * x ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f := by
    refine (b _).2 ⟨mul_mem (gen_le _ _ (algebra_map_mem_gen trivial)) hx, fun V hV => ?_⟩
    rw [← Finset.prod_erase_mul _ _ (fin.mem_toFinset.2 hV), map_mul, mul_assoc]
    exact mul_mem ((V.above _).2 (prod_mem fun V _ => scaled_height V)) (ha V)
  have := mul_mem (algebra_map_mem_gen (a := (∏ V ∈ fin.toFinset, a V)⁻¹) (Subring.mem_top _))
    (gen_mono_x le_top subset_rfl (hs.ge this))
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ p0, map_one, one_mul] at this

theorem existence_data_structure.rational_function (hd : d ≠ 0) (hC : derivation_valuation_condition_valuation_derivation_degree d C) (H : existence_data_structure W Q d C f η) : ∃ s : Finset (reduction_problem_data K L m),
    (∀ c ∈ s, c.φ = f ∧ c.hahn_series_embedding_condition W ⊤ ∧ c.good_function_structure_probabilistic_independence_bounds W.toSubring Q ∧ is_unit_in_subring_valuation_ring_axioms (c.ring W.toSubring) (η / c.log_of_bounded Q d ^ 16)) ∧
      ∃ β : reduction_problem_data K L m → L, (∀ c, β c ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f) ∧ ∑ c ∈ s, β c * c.val c.h = 1 := by
  obtain ⟨ν, t, -⟩ := H.chain_from_atTop_convergence
  let S : Set (reduction_problem_data K L m) := {c | c.φ = f ∧ c.hahn_series_embedding_condition W ⊤ ∧ c.good_function_structure_probabilistic_independence_bounds W.toSubring Q ∧
    is_unit_in_subring_valuation_ring_axioms (c.ring W.toSubring) (η / c.log_of_bounded Q d ^ 16)}
  have const : ∀ a ∈ W, algebraMap K L a ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f := fun a ha => gen_le _ _ (algebra_map_mem_gen ha)
  have mem : ∀ c ∈ S, c.val c.h ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f := by
    rintro c ⟨rfl, c₁, c₂, -⟩
    exact val_poly_in_subring c (gen_le _ _ (mem_gen_of_mem_set rfl)) c₁.1 fun i j => const _ (c₂.coeff i j).2
  let v : reduction_problem_data K L m → integral_closure_gen_valuation_ring_axioms W.toSubring f := fun c => if hc : c ∈ S then ⟨_, mem c hc⟩ else 0
  have frame_derivative_formula : ∀ c ∈ S, (v c : L) = c.val c.h := fun c hc => by simp only [v, dite_eq_left hc]
  have top : Ideal.span (v '' S) = ⊤ := by
    by_contra ne
    obtain ⟨U₀, le, hU₀⟩ := Ideal.image_subset_nonunits_valuationSubring _ ne
    obtain ⟨U, index_map_fin2_to_fin7, hU⟩ := exists_K_from_positive_definite (W := W) U₀ fun a ha => le (const a ha)
    have lt : ∀ c ∈ S, U.valuation (c.val c.h) < 1 := fun c hc =>
      hU _ (U₀.mem_nonunits_iff.1 (hU₀ ⟨v c, Ideal.subset_span ⟨c, hc, rfl⟩, frame_derivative_formula c hc⟩))
    obtain ⟨c, p, c₁, hp, c₂, c₃⟩ := h.tail_span K L W hW f m Q ν t d C hd hC 16 η H.chain_polynomial
    have := lt c ⟨c₁, c₃⟩
    rw [c₂, reduction_problem_data.val, aevalAeval_C, c₁] at this
    obtain ⟨a, scaled_height, ha⟩ := exists_rational_root (W := W) U hp (fun i => by simpa [c₂] using (c₃.2.1.coeff 0 i).2) this
    obtain ⟨c, c₁, c₂, c₃⟩ := (h.torsor_construction K L W hW f m Q ν t d C hd hC).2.2 16 η H.chain_polynomial U index_map_fin2_to_fin7
      (fun c => ha.not_ge (c.2 a)) (by
        simpa using add_mem ((U.valuation_le_one_iff _).1 ha.le) ((index_map_fin2_to_fin7 a).2 scaled_height))
    have hc : c ∈ S := ⟨c₁, ⟨c₂.1, c₂.2.1, fun _ _ => trivial⟩, c₃⟩
    exact (lt c hc).ne (valuation_unit_has_val_one c₃.1.ne ((U.valuation_le_one_iff _).1 (lt c hc).le)
      (c₂.2.2 (mem_gen_of_mem_set (by simp))))
  obtain ⟨s, hs, β, hβ⟩ := (Submodule.mem_span_image_iff_exists_fun _).1 ((Ideal.eq_top_iff_one _).1 top)
  refine ⟨s, fun c hc => hs hc, fun c => if hc : c ∈ s then β ⟨c, hc⟩ else 0, fun c => ?_, ?_⟩
  · dsimp only
    split_ifs
    exacts [Subtype.prop _, zero_mem _]
  · have := congrArg (Subring.subtype _) hβ
    rw [map_sum, map_one] at this
    rw [← this, ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun c _ => by simp [frame_derivative_formula c (hs c.2)]

theorem global_map (tr : Transcendental K f) (he : ∀ i, e i ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f)
    (hi : LinearIndependent (ResidueField W) fun i (V : relevant_valuations_set W f) => V.1.subgroup_map (e i)) :
    ∃ (γ : Fin n → L) (p : Fin n → Fin n → K[X]) (i : Fin n → ℕ), (∀ a, γ a ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f) ∧
    (∀ a a', trace_represented_by_polynomial f (e a * γ a') (p a a')) ∧
      is_unit_in_subring_valuation_ring_axioms W.toSubring (Matrix.of fun a a' => (p a a').coeff (i a')).det := by
  obtain ⟨-, -, -, -, b, T, -⟩ := h.closure K L W hW f tr
  choose p hp w_is using fun (a : Fin n) (γ : integral_closure_gen_valuation_ring_axioms W.toSubring f) => T _ (mul_mem (he a) γ.2)
  let w : integral_closure_gen_valuation_ring_axioms W.toSubring f × ℕ → Fin n → W := fun x a => ⟨(p a x.1).coeff x.2, w_is _ _ _⟩
  obtain ⟨σ, hσ⟩ := pairwise_gcd_decomposition (fun x a => residue W (w x a)) fun c hc => by
    choose c' hc' using fun a => residue_surjective (c a)
    have small := (h.frame K L W hW f tr).2.1 (∑ a, algebraMap K L (c' a) * e a)
      (sum_mem fun a _ => mul_mem (gen_le _ _ (algebra_map_mem_gen (c' a).2)) (he a)) fun β hβ q i hq => by
        have : q = ∑ a, (c' a : K) • p a ⟨β, hβ⟩ := by
          refine transcendental_iff_injective.1 tr ?_
          rw [← hq, map_sum, Finset.sum_mul, map_sum, IntermediateField.coe_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [map_smul, ← hp, mul_assoc, ← Algebra.smul_def, LinearMap.map_smul_of_tower]
          rfl
        have z := hc (⟨β, hβ⟩, i)
        simp only [← hc', ← map_mul, ← map_sum] at z
        rw [residue_eq_zero_iff, W.valuation_lt_one_iff] at z
        simpa [this, w] using z
    refine funext (Fintype.linearIndependent_iff.1 hi c (funext fun V => ?_))
    have eval_at_point_derivation_wronskian_galois_invariance := fun a => ((b _).1 (he a)).2 V.1 V.2
    have := (V.1.residue_hahn_series_zero_iff ((V.1.V.valuation_le_one_iff _).1 (small V.1 V.2).le)).2 (small V.1 V.2)
    have e' : ∑ a, algebraMap K L (c' a) * e a = (∑ a, V.1.hahn_series_algebra_map_eventual_arithmetic_properties (c' a) * ⟨e a, eval_at_point_derivation_wronskian_galois_invariance a⟩ : V.1.V) := by
      rw [AddSubmonoidClass.coe_finsetSum]; rfl
    rw [e', V.1.extend_valuation_coe, map_sum] at this
    rw [Finset.sum_apply]
    refine (Finset.sum_congr rfl fun a _ => ?_).trans this
    rw [Pi.smul_apply, Algebra.smul_def, map_mul, ← hc', V.1.extend_valuation_mem (eval_at_point_derivation_wronskian_galois_invariance a)]
    rfl
  refine ⟨fun a => (σ a).1, fun a a' => p a (σ a').1, fun a => (σ a).2, fun a => (σ a).1.2, fun a a' => hp _ _, ?_⟩
  let M : Matrix (Fin n) (Fin n) W := .of fun a a' => w (σ a') a
  have u : IsUnit M.det := by
    rw [← residue_ne_zero_iff_isUnit, RingHom.map_det]; exact hσ
  have e' : (Matrix.of fun a a' => (p a (σ a').1).coeff (σ a').2).det = (M.det : K) := (W.subtype.map_det M).symm
  have v := (W.valuation_eq_one_iff _).1 u
  rw [e']
  exact ⟨fun z => by simp [z] at v, M.det.2, (W.valuation_le_one_iff _).1 (by rw [map_inv₀, v, inv_one])⟩

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_structure_existence
