import Proofs.valuation_wronskian_implications
import Proofs.kahler_formally_smooth
import Proofs.polynomial_root_factorization
import Proofs.transcendental_kahler_derivation

open KaehlerDifferential
open scoped TensorProduct

namespace bounded_height_framework_2.schneider_transcendence_height.transcendental_derivation_valuation

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem valuation_additive_multiplication {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) : log_derivatives k (x * y) = log_derivatives k x + log_derivatives k y := by
  simp only [log_derivatives, Derivation.leibniz, smul_add, smul_smul, mul_inv]
  have h1 : x⁻¹ * y⁻¹ * x = y⁻¹ := by field_simp
  have h2 : x⁻¹ * y⁻¹ * y = x⁻¹ := by field_simp
  rw [h1, h2, add_comm]

variable (k) in
noncomputable def computable_pair_computable_function_closure_5_2 (l : L → ℚ) (y : L) : Ω[L⁄k] × L := (log_derivatives k y, (l y : L))

variable {O : ValuationSubring L} {l : L → ℚ}

theorem valuation_mul_transcendental_derivation_valuation_3 [CharZero L] (hl : valuation_function_property O l) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    computable_pair_computable_function_closure_5_2 k l (x * y) = computable_pair_computable_function_closure_5_2 k l x + computable_pair_computable_function_closure_5_2 k l y := by
  ext
  · simp [computable_pair_computable_function_closure_5_2, valuation_additive_multiplication hx hy]
  · simp [computable_pair_computable_function_closure_5_2, hl.1 x y hx hy]

theorem valuation_one_transcendental_derivation_valuation_3 (hl : valuation_function_property O l) : computable_pair_computable_function_closure_5_2 k l (1 : L) = 0 := by
  ext
  · simp [computable_pair_computable_function_closure_5_2, log_derivatives]
  · simp [computable_pair_computable_function_closure_5_2, hl.2 1 (by simp)]

theorem valuation_div_transcendental_derivation_valuation_3 [CharZero L] (hl : valuation_function_property O l) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    computable_pair_computable_function_closure_5_2 k l (x / y) = computable_pair_computable_function_closure_5_2 k l x - computable_pair_computable_function_closure_5_2 k l y := by
  have h := valuation_mul_transcendental_derivation_valuation_3 (k := k) hl (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ x hy] at h
  rw [h, add_sub_cancel_right]

theorem valuation_multiset_prod_transcendental_derivation_valuation_3 [CharZero L] (hl : valuation_function_property O l) (s : Multiset L) (hs : ∀ x ∈ s, x ≠ 0) :
    computable_pair_computable_function_closure_5_2 k l s.prod = (s.map (computable_pair_computable_function_closure_5_2 k l)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [valuation_one_transcendental_derivation_valuation_3 hl]
  | cons a s ih =>
    have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ x ∈ s, x ≠ 0 := fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    have hp : s.prod ≠ 0 := Multiset.prod_ne_zero fun h => hs' 0 h rfl
    rw [Multiset.prod_cons, valuation_mul_transcendental_derivation_valuation_3 hl ha hp, ih hs', Multiset.map_cons, Multiset.sum_cons]

theorem valuation_add_decomposition {u s b : L} (hu : u ≠ 0) (hs : s ≠ 0) (hb : b ≠ 0) (h : u = s + b) :
    computable_pair_computable_function_closure_5_2 k l u = (s / u) • computable_pair_computable_function_closure_5_2 k l s + (b / u) • computable_pair_computable_function_closure_5_2 k l b +
      (0, (l u : L) - s / u * l s - b / u * l b) := by
  ext
  · simp only [computable_pair_computable_function_closure_5_2, log_derivatives, Prod.fst_add, Prod.smul_fst, smul_smul, add_zero]
    rw [h, Derivation.map_add, smul_add, ← h]
    congr 2 <;> field_simp
  · simp only [computable_pair_computable_function_closure_5_2, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    ring

theorem rational_in_val_ring [CharZero k] (hk : ∀ a : k, algebraMap k L a ∈ O) (q : ℚ) : (q : L) ∈ O := by
  rw [← map_ratCast (algebraMap k L)]
  exact hk _

theorem valuation_log_ratio_bound [CharZero k] (hk : ∀ a : k, algebraMap k L a ∈ O) (hl : valuation_function_property O l) {x u : L}
    (hx : x ≠ 0) (hu : u ≠ 0) (hxu : O.valuation x ≤ O.valuation u) :
    O.valuation (x / u * ((l u : L) - l x)) < 1 := by
  rcases lt_or_eq_of_le hxu with hlt | heq
  · have hq : O.valuation ((l u : L) - l x) ≤ 1 := by
      rw [ValuationSubring.valuation_le_one_iff]
      exact O.sub_mem (rational_in_val_ring hk _) (rational_in_val_ring hk _)
    have hd : O.valuation (x / u) < 1 := by
      rw [map_div₀]
      exact (div_lt_one₀ ((Valuation.pos_iff _).2 hu)).2 hlt
    rw [map_mul]
    exact mul_lt_of_lt_of_le_one hd hq
  · have h1 : O.valuation (u / x) = 1 := by
      rw [map_div₀, heq, div_self]
      simpa using hu
    have h2 : l u = l x := by
      have := hl.1 x (u / x) hx (div_ne_zero hu hx)
      rw [mul_div_cancel₀ u hx, hl.2 _ h1, add_zero] at this
      exact this
    simp [h2]

theorem valuation_log_remainder_bound [CharZero k] (hk : ∀ a : k, algebraMap k L a ∈ O) (hl : valuation_function_property O l) {u s b : L}
    (hu : u ≠ 0) (hs : s ≠ 0) (hb : b ≠ 0) (h : u = s + b) (transcendence_basis_implies_intermediate_field_generation : O.valuation s ≤ O.valuation u) :
    O.valuation ((l u : L) - s / u * l s - b / u * l b) < 1 := by
  have hbu : O.valuation b ≤ O.valuation u := by
    have : b = u - s := by rw [h]; ring
    rw [this]
    exact (Valuation.map_sub _ _ _).trans (max_le le_rfl transcendence_basis_implies_intermediate_field_generation)
  have h1 : s / u + b / u = 1 := by rw [← add_div, ← h, div_self hu]
  have h2 : (l u : L) - s / u * l s - b / u * l b =
      s / u * ((l u : L) - l s) + b / u * ((l u : L) - l b) := by
    linear_combination (-(l u : L)) * h1
  rw [h2]
  exact Valuation.map_add_lt _ (valuation_log_ratio_bound hk hl hs hu transcendence_basis_implies_intermediate_field_generation) (valuation_log_ratio_bound hk hl hb hu hbu)

theorem exists_deriv_killing_transcendental [CharZero k] (E : IntermediateField k L) (t : L) (ht : Transcendental E t) :
    ∃ π : Ω[L⁄k] →ₗ[L] L, (∀ y ∈ E, π (D k L y) = 0) ∧ π (D k L t) = 1 := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  set F := IntermediateField.adjoin E {t}
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap E F).injective
  set t' : F := ⟨t, IntermediateField.mem_adjoin_simple_self E t⟩
  have hD : D E F t' ≠ 0 := kaehler_differential_nonzero_transcendental E L t ht
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual F Ω[F⁄E], φ (D E F t') ≠ 0 := by
    by_contra! h
    exact hD ((Module.forall_dual_apply_eq_zero_iff F _).1 h)
  set eval_alg_hom : Module.Dual F Ω[F⁄E] := (φ (D E F t'))⁻¹ • φ
  have hφ1 : eval_alg_hom (D E F t') = 1 := by simp [eval_alg_hom, hφ]
  set g : L ⊗[F] Ω[F⁄E] →ₗ[L] L := eval_alg_hom.baseChange L
  have hg : g (1 ⊗ₜ D E F t') = 1 := by simp [g, hφ1]
  set f := KaehlerDifferential.mapBaseChange E F L
  obtain ⟨f', hf'⟩ := f.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (kaehler_differential_map_base_change_injective E F L))
  refine ⟨(g ∘ₗ f') ∘ₗ KaehlerDifferential.map k E L L, fun y hy => ?_, ?_⟩
  · have : D E L y = 0 := by
      rw [show y = algebraMap E L ⟨y, hy⟩ from rfl]
      exact (D E L).map_algebraMap _
    simp [KaehlerDifferential.map_D, this]
  · have hft : f (1 ⊗ₜ D E F t') = D E L t := by
      simp [f, KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D, t']
    have : f' (D E L t) = 1 ⊗ₜ D E F t' := by
      rw [← hft, ← LinearMap.comp_apply, hf', LinearMap.id_apply]
    simp [KaehlerDifferential.map_D, this, hg]

variable (k) in
noncomputable def frobenius_like_linear_map (l : L → ℚ) (π : Ω[L⁄k] →ₗ[L] L) (s : L) :
    (Ω[L⁄k] × L) →ₗ[L] Ω[L⁄k] × L :=
  LinearMap.id - LinearMap.smulRight (s • (π ∘ₗ LinearMap.fst L _ L)) (computable_pair_computable_function_closure_5_2 k l s)

theorem linear_map_subtraction_eval (π : Ω[L⁄k] →ₗ[L] L) (s : L) (x : Ω[L⁄k] × L) :
    frobenius_like_linear_map k l π s x = x - (s * π x.1) • computable_pair_computable_function_closure_5_2 k l s := by
  simp [frobenius_like_linear_map]

theorem valuation_in_lattice (E : IntermediateField k L) {y : L} (hy : y ∈ E) (hy0 : y ≠ 0) :
    computable_pair_computable_function_closure_5_2 k l y ∈ extended_span k O l E :=
  Submodule.subset_span (Or.inl ⟨y, ⟨hy, hy0⟩, rfl⟩)

theorem small_element_in_lattice {c : L} (E : Set L) (hc : O.valuation c < 1) :
    ((0 : Ω[L⁄k]), c) ∈ extended_span k O l E :=
  Submodule.subset_span (Or.inr ⟨c, hc, rfl⟩)

end bounded_height_framework_2.schneider_transcendence_height.transcendental_derivation_valuation

namespace bounded_height_framework_2.schneider_transcendence_height

open transcendental_derivation_valuation

theorem transcendental_projection_existence_corollary : transcendental_projection_existence := by
  intro k L _ _ _ _ O l E _ t T hk hl ht hT
  classical
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨π, h_pi_in_e, pi_t_ne_zero⟩ := exists_deriv_killing_transcendental E t ht
  have hf : ∀ z : L, ∃ (c : E) (P Q : Multiset E), z ∈ T → z ≠ 0 → c ≠ 0 ∧
      z = algebraMap E L c * (P.map fun a => t - algebraMap E L a).prod /
        (Q.map fun a => t - algebraMap E L a).prod := by
    intro z
    by_cases h : z ∈ T ∧ z ≠ 0
    · obtain ⟨c, P, Q, hc, hz⟩ := evaluation_of_sl2_at_point E L t z (hT z h.1) h.2
      exact ⟨c, P, Q, fun _ _ => ⟨hc, hz⟩⟩
    · exact ⟨1, 0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose c P Q h_factorization_5 using hf
  set A : Multiset E := ∑ z ∈ T, (P z + Q z)
  obtain ⟨a0, ha0⟩ : ∃ a0 : E, ∀ a ∈ A,
      O.valuation (t - algebraMap E L a0) ≤ O.valuation (t - algebraMap E L a) := by
    by_cases kernel_nonzero : A.toFinset.Nonempty
    · obtain ⟨a0, -, h⟩ := A.toFinset.exists_min_image
        (fun a : E => O.valuation (t - algebraMap E L a)) kernel_nonzero
      exact ⟨a0, fun a ha => h a (Multiset.mem_toFinset.2 ha)⟩
    · exact ⟨0, fun a ha => absurd ⟨a, Multiset.mem_toFinset.2 ha⟩ kernel_nonzero⟩
  have kernel_nonzero : ∀ a : E, t - algebraMap E L a ≠ 0 := fun a h =>
    ht (by rw [sub_eq_zero.1 h]; exact isAlgebraic_algebraMap a)
  set s : L := t - algebraMap E L a0 with hs
  have hs0 : s ≠ 0 := kernel_nonzero a0
  have h_pi_3 : ∀ y ∈ E, π (log_derivatives k y) = 0 := fun y hy => by simp [log_derivatives, h_pi_in_e y hy]
  have h_norm_le_add : π (log_derivatives k s) = s⁻¹ := by
    simp [log_derivatives, hs, pi_t_ne_zero, h_pi_in_e _ a0.2]
  have hfix : ∀ y ∈ E, frobenius_like_linear_map k l π s (computable_pair_computable_function_closure_5_2 k l y) = computable_pair_computable_function_closure_5_2 k l y := fun y hy => by
    simp [linear_map_subtraction_eval, computable_pair_computable_function_closure_5_2, h_pi_3 y hy]
  have h_frobenius_zero : ∀ μ : L, frobenius_like_linear_map k l π s ((0 : Ω[L⁄k]), μ) = (0, μ) := fun μ => by
    simp [linear_map_subtraction_eval]
  have h_forall_b_y : frobenius_like_linear_map k l π s (computable_pair_computable_function_closure_5_2 k l s) = 0 := by
    simp [linear_map_subtraction_eval, computable_pair_computable_function_closure_5_2, h_norm_le_add, hs0]
  have hfac : ∀ a ∈ A, frobenius_like_linear_map k l π s (computable_pair_computable_function_closure_5_2 k l (t - algebraMap E L a)) ∈ extended_span k O l E := by
    intro a ha
    by_cases h_idempotent_8 : a = a0
    · rw [h_idempotent_8, ← hs, h_forall_b_y]
      exact zero_mem _
    set u := t - algebraMap E L a
    set b : L := algebraMap E L a0 - algebraMap E L a
    have h_b_le_e : b ∈ E := E.sub_mem a0.2 a.2
    have corollary_Q : b ≠ 0 := fun h => h_idempotent_8 (by
      have := sub_eq_zero.1 h
      exact ((algebraMap E L).injective this).symm)
    have hu : u = s + b := by simp only [u, s, b]; ring
    rw [valuation_add_decomposition (kernel_nonzero a) hs0 corollary_Q hu, map_add, map_add, map_smul, map_smul, h_forall_b_y, smul_zero,
      zero_add, hfix b h_b_le_e, h_frobenius_zero]
    have transcendence_basis_implies_intermediate_field_generation := ha0 a ha
    have hbu : O.valuation (b / u) ≤ 1 := by
      have : b = u - s := by rw [hu]; ring
      rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 (kernel_nonzero a)), this]
      exact (Valuation.map_sub _ _ _).trans (max_le le_rfl transcendence_basis_implies_intermediate_field_generation)
    refine add_mem ?_ (small_element_in_lattice _ (valuation_log_remainder_bound hk hl (kernel_nonzero a) hs0 corollary_Q hu transcendence_basis_implies_intermediate_field_generation))
    exact Submodule.smul_mem _ (⟨b / u, (O.valuation_le_one_iff _).1 hbu⟩ : O)
      (valuation_in_lattice E h_b_le_e corollary_Q)
  refine ⟨frobenius_like_linear_map k l π s, fun y hy c => ?_, fun z hypothesis_z norm_nonneg_z => ?_⟩
  · simp [linear_map_subtraction_eval, h_pi_in_e y hy]
  · obtain ⟨hc, hz⟩ := h_factorization_5 z hypothesis_z norm_nonneg_z
    show frobenius_like_linear_map k l π s (computable_pair_computable_function_closure_5_2 k l z) ∈ _
    have hmem : ∀ R : Multiset E, R ≤ A →
        frobenius_like_linear_map k l π s (computable_pair_computable_function_closure_5_2 k l (R.map fun a => t - algebraMap E L a).prod) ∈
          extended_span k O l E := by
      intro R hR
      have r_nonneg : ∀ x ∈ R.map fun a => t - algebraMap E L a, x ≠ 0 := by
        intro x hx
        obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hx
        exact kernel_nonzero a
      rw [valuation_multiset_prod_transcendental_derivation_valuation_3 hl _ r_nonneg, map_multiset_sum, Multiset.map_map, Multiset.map_map]
      exact multiset_sum_mem _ fun x hx => by
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
        exact hfac a (Multiset.mem_of_le hR ha)
    have h_z_in_analytic : P z + Q z ≤ A :=
      Finset.single_le_sum (f := fun z => P z + Q z) (fun _ _ => by simp) hypothesis_z
    have shift_span_pair_third : P z ≤ A := (Multiset.le_add_right _ _).trans h_z_in_analytic
    have bounded_section_degree : Q z ≤ A := (Multiset.le_add_left _ _).trans h_z_in_analytic
    have hc0 : algebraMap E L (c z) ≠ 0 := (map_ne_zero _).2 hc
    have hn : ∀ R : Multiset E, (R.map fun a => t - algebraMap E L a).prod ≠ 0 := fun R =>
      Multiset.prod_ne_zero fun h => by
        obtain ⟨a, -, ha⟩ := Multiset.mem_map.1 h
        exact kernel_nonzero a ha
    rw [hz, valuation_div_transcendental_derivation_valuation_3 hl (mul_ne_zero hc0 (hn _)) (hn _), valuation_mul_transcendental_derivation_valuation_3 hl hc0 (hn _), map_sub, map_add,
      hfix (algebraMap E L (c z)) (c z).2]
    exact sub_mem (add_mem (valuation_in_lattice E (c z).2 hc0) (hmem _ shift_span_pair_third)) (hmem _ bounded_section_degree)

end bounded_height_framework_2.schneider_transcendence_height
