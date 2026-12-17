module
public import Proofs.weighted_inequality_algebra
public import Proofs.derivation_coefficient_bounds
public import Proofs.finite_place_valuation_sums
public import Proofs.valuation_ring_hom_properties_3

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
namespace telescoping_and_valuation_sums
open NumberField Height Module MvPolynomial bounded_height_framework.V

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data_structure_derivation_height_main ρ}
  {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

def step_family (Φ : ω.good_basis_structure_derivation_height_main o ξ) : List (Fin Φ.n) → K → List (Fin Φ.n × K)
  | [], _ => []
  | j :: w, g => (j, compose_derivations_linear_map Φ w g) :: step_family Φ w g

theorem build_indexed_pair_list_length (Φ : ω.good_basis_structure_derivation_height_main o ξ) (w : List (Fin Φ.n)) (g : K) :
    (step_family Φ w g).length = w.length := by
  induction w with
  | nil => rfl
  | cons j w ih => simp [step_family, ih]

theorem nonzero_val_implies_membership {F : Type} [Field F] (z : pointed_stalk_hom K F) {y : K} (h : z.val y ≠ 0) : y ∈ z.A := by
  by_contra hy
  exact h (by simp [pointed_stalk_hom.val, hy])

theorem telescope (Φ : ω.good_basis_structure_derivation_height_main o ξ) {F : Type} [Field F] (z : pointed_stalk_hom K F) (v : AbsoluteValue F ℝ)
    (w : List (Fin Φ.n)) (g : K)
    (hA : ∀ p ∈ step_family Φ w g, p.2 ∈ z.A ∧ Φ.D p.1 p.2 / p.2 ∈ z.A ∧ Φ.D p.1 p.2 ∈ z.A)
    (h0 : z.val (compose_derivations_linear_map Φ w g) ≠ 0) :
    (∀ p ∈ step_family Φ w g, Φ.D p.1 p.2 ≠ 0) ∧ z.val g ≠ 0 ∧
      -Real.log (v (z.val g)) = ((step_family Φ w g).map fun p => Real.log (v (z.val (Φ.D p.1 p.2 / p.2)))).sum -
        Real.log (v (z.val (compose_derivations_linear_map Φ w g))) := by
  induction w with
  | nil => exact ⟨by simp [step_family], h0, by simp [step_family]⟩
  | cons j w ih =>
    have hu := hA (j, compose_derivations_linear_map Φ w g) List.mem_cons_self
    have h_dual_deriv_2 : z.val (Φ.D j (compose_derivations_linear_map Φ w g)) ≠ 0 := h0
    have h_deriv_ne_zero_2 : Φ.D j (compose_derivations_linear_map Φ w g) ≠ 0 := fun h => h_dual_deriv_2 (by rw [h, z.valuation_zero_maps_zero])
    have hu0 : compose_derivations_linear_map Φ w g ≠ 0 := fun h => h_deriv_ne_zero_2 (by rw [h, map_zero])
    have hmul : z.val (Φ.D j (compose_derivations_linear_map Φ w g) / compose_derivations_linear_map Φ w g) * z.val (compose_derivations_linear_map Φ w g) =
        z.val (Φ.D j (compose_derivations_linear_map Φ w g)) := by
      rw [← z.valuation_preserves_multiplication_algebraic_independence_derivations_2 hu.2.1 hu.1, div_mul_cancel₀ _ hu0]
    have hzu : z.val (compose_derivations_linear_map Φ w g) ≠ 0 := fun h => h_dual_deriv_2 (by rw [← hmul, h, mul_zero])
    have hq : z.val (Φ.D j (compose_derivations_linear_map Φ w g) / compose_derivations_linear_map Φ w g) ≠ 0 := fun h => h_dual_deriv_2 (by rw [← hmul, h, zero_mul])
    obtain ⟨ih1, ih2, ih3⟩ := ih (fun p hp => hA p (List.mem_cons_of_mem _ hp)) hzu
    refine ⟨fun p hp => ?_, ih2, ?_⟩
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact h_deriv_ne_zero_2
      · exact ih1 p hp
    · rw [show step_family Φ (j :: w) g = (j, compose_derivations_linear_map Φ w g) :: step_family Φ w g from rfl, List.map_cons, List.sum_cons, ih3,
        compose_derivations_cons_step, ← hmul, map_mul, Real.log_mul (v.pos hq).ne' (v.pos hzu).ne']
      ring

theorem list_subtype_lift {α : Type} {p : α → Prop} (l : List α) (h : ∀ a ∈ l, p a) :
    ∃ L : List {a // p a}, L.map Subtype.val = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a l ih =>
    obtain ⟨L, hL⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    exact ⟨⟨a, h a List.mem_cons_self⟩ :: L, by simp [hL]⟩

theorem range_sum_extends_list_sum {α : Type} (L : List α) (f : α → ℝ) {N : ℕ} (hN : L.length ≤ N) :
    ∑ s ∈ Finset.range N, ((L[s]?).map f).getD 0 = (L.map f).sum := by
  induction L generalizing N with
  | nil => simp
  | cons a L ih =>
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by simp at hN; omega⟩
    rw [Finset.sum_range_succ']
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some,
      List.map_cons, List.sum_cons]
    rw [ih (by simpa using hN)]
    ring

theorem homogeneous_eval_scales_by_power {p : MvPolynomial (Fin (r + 1)) k} {e : ℕ} (hp : p.IsHomogeneous e) (c : K)
    (x : Fin (r + 1) → K) : aeval (fun l => c * x l) p = c ^ e * aeval x p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have total_coeff_degree := hp (mem_support_iff.mp hα)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] at total_coeff_degree
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

theorem homogeneous_aeval_factorization_telescoping_and_valuation_sums {ι' : Type} (σ : ι' → MvPolynomial (Fin (r + 1)) k) {e : ℕ} {i : ι'}
    (hσ : (σ i).IsHomogeneous e) {b : Fin (r + 1)} (hb : ξ b ≠ 0) :
    aeval ξ (σ i) = aeval_ratio_substitution ξ σ b i * ξ b ^ e := by
  have h : ξ = fun l => ξ b * (ξ l / ξ b) := funext fun l => by field_simp
  rw [aeval_ratio_substitution, mul_comm]
  conv_lhs => rw [h]
  exact homogeneous_eval_scales_by_power hσ _ _

theorem log_sup_bound_telescoping (Φ : ω.good_basis_structure_derivation_height_main o ξ) {ι' : Type} [Finite ι'] (σ : ι' → MvPolynomial (Fin (r + 1)) k)
    {e : ℕ} (hσ : ∀ i, (σ i).IsHomogeneous e) {F : Type} [Field F] (z : pointed_stalk_hom K F) (v : AbsoluteValue F ℝ)
    (b : Fin (r + 1)) (hb : ∀ l, v (z.val (ξ l)) ≤ v (z.val (ξ b))) (corollary_Q : z.val (ξ b) ≠ 0)
    (y : ι' × List (Fin Φ.n)) (hcf : aeval_ratio_substitution ξ σ b y.1 ∈ z.A)
    (hA : ∀ p ∈ step_family Φ y.2 (aeval_ratio_substitution ξ σ b y.1), p.2 ∈ z.A ∧ Φ.D p.1 p.2 / p.2 ∈ z.A ∧ Φ.D p.1 p.2 ∈ z.A)
    {κ : ℝ} (hy : 1 ≤ κ * v (z.val (compose_derivations_linear_map Φ y.2 (aeval_ratio_substitution ξ σ b y.1)))) :
    Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) ≤
      ((step_family Φ y.2 (aeval_ratio_substitution ξ σ b y.1)).map fun p => Real.log (v (z.val (Φ.D p.1 p.2 / p.2)))).sum +
        Real.log κ := by
  have bound_le_t : ξ b ∈ z.A := nonzero_val_implies_membership z corollary_Q
  have tail_in_ball : ξ b ≠ 0 := fun h => corollary_Q (by rw [h, z.valuation_zero_maps_zero])
  have hw0 : z.val (compose_derivations_linear_map Φ y.2 (aeval_ratio_substitution ξ σ b y.1)) ≠ 0 := by
    intro h
    rw [h, map_zero, mul_zero] at hy
    linarith
  obtain ⟨-, hg0, h_telescope_result⟩ := telescope Φ z v y.2 _ hA hw0
  have h_ne_zero_3 := v.pos hw0
  have hκ : 0 < κ := by
    by_contra h
    push_neg at h
    nlinarith
  have h_infinite_place_3 : -Real.log (v (z.val (compose_derivations_linear_map Φ y.2 (aeval_ratio_substitution ξ σ b y.1)))) ≤ Real.log κ := by
    have := Real.log_le_log (by norm_num) hy
    rw [Real.log_one, Real.log_mul hκ.ne' h_ne_zero_3.ne'] at this
    linarith
  have h_pos_x : 0 < v (z.val (ξ b)) := v.pos corollary_Q
  have hsup : (⨆ l, v (z.val (ξ l))) = v (z.val (ξ b)) :=
    le_antisymm (ciSup_le hb) (le_ciSup (f := fun l => v (z.val (ξ l))) (Set.finite_range _).bddAbove b)
  have v_le_bound_expr : z.val (aeval ξ (σ y.1)) = z.val (aeval_ratio_substitution ξ σ b y.1) * z.val (ξ b) ^ e := by
    rw [homogeneous_aeval_factorization_telescoping_and_valuation_sums σ (hσ y.1) tail_in_ball, z.valuation_preserves_multiplication_algebraic_independence_derivations_2 hcf (pow_mem bound_le_t e), z.valuation_preserves_power bound_le_t]
  have valuation_positive : 0 < v (z.val (aeval_ratio_substitution ξ σ b y.1)) := v.pos hg0
  have h_pow_pos : 0 < v (z.val (aeval_ratio_substitution ξ σ b y.1)) * v (z.val (ξ b)) ^ e := mul_pos valuation_positive (pow_pos h_pos_x e)
  have hle : v (z.val (aeval_ratio_substitution ξ σ b y.1)) * v (z.val (ξ b)) ^ e ≤ ⨆ i, v (z.val (aeval ξ (σ i))) := by
    rw [← map_pow, ← map_mul, ← v_le_bound_expr]
    exact le_ciSup (f := fun i => v (z.val (aeval ξ (σ i)))) (Set.finite_range _).bddAbove y.1
  have hc0 := valuation_positive.ne'
  have h_log_height_nonneg_4 := (pow_pos h_pos_x e).ne'
  rw [hsup]
  calc Real.log (v (z.val (ξ b)) ^ e / ⨆ i, v (z.val (aeval ξ (σ i))))
      ≤ Real.log (v (z.val (ξ b)) ^ e / (v (z.val (aeval_ratio_substitution ξ σ b y.1)) * v (z.val (ξ b)) ^ e)) :=
        Real.log_le_log (div_pos (pow_pos h_pos_x e) (lt_of_lt_of_le h_pow_pos hle))
          (div_le_div_of_nonneg_left (pow_pos h_pos_x e).le h_pow_pos hle)
    _ = -Real.log (v (z.val (aeval_ratio_substitution ξ σ b y.1))) := by
        rw [show v (z.val (ξ b)) ^ e / (v (z.val (aeval_ratio_substitution ξ σ b y.1)) * v (z.val (ξ b)) ^ e) =
          (v (z.val (aeval_ratio_substitution ξ σ b y.1)))⁻¹ by field_simp, Real.log_inv]
    _ ≤ _ := by rw [h_telescope_result]; linarith

end telescoping_and_valuation_sums

open NumberField Module MvPolynomial bounded_height_framework.V

theorem main_result_28 : telescoping_and_valuation_sums := by
  intro log_ratio_nonneg k _ _ r ι ρ hρ ω K _ _ o ξ Φ ι' _ σ e hσ hNO
  classical
  haveI : Fintype ι' := Fintype.ofFinite ι'
  have hrel := fun b (hb : ξ b ≠ 0) => telescoping_and_valuation_sums.algebraic_element_satisfies_polynomial Φ σ hNO b hb
  choose Y 𝒢 cs M hY using hrel
  let field_bound_b_exponential : Fin (r + 1) → Finset (ι' × List (Fin Φ.n)) := fun b => if hb : ξ b ≠ 0 then Y b hb else ∅
  let g_of_b : Fin (r + 1) → Finset K := fun b => if hb : ξ b ≠ 0 then 𝒢 b hb else ∅
  let support_finset_2 : Fin (r + 1) → Finset k := fun b => if hb : ξ b ≠ 0 then cs b hb else ∅
  let graded_module_and_diophantine_approximation : Fin (r + 1) → ℕ := fun b => if hb : ξ b ≠ 0 then M b hb else 0
  let finset_indices : Finset (Fin (r + 1) × (ι' × List (Fin Φ.n))) :=
    Finset.univ.biUnion fun b => (field_bound_b_exponential b).image fun y => (b, y)
  let N : ℕ := ∑ p ∈ finset_indices, p.2.2.length
  let finset_pairs : Finset (Fin Φ.n × K) :=
    finset_indices.biUnion fun p => (telescoping_and_valuation_sums.step_family Φ p.2.2 (telescoping_and_valuation_sums.aeval_ratio_substitution ξ σ p.1 p.2.1)).toFinset
  let S' : Finset (Fin Φ.n × K) := finset_pairs.filter fun p => Φ.D p.1 p.2 ≠ 0
  let finset_insert : Finset k := insert 1 (Finset.univ.biUnion support_finset_2)
  obtain ⟨R, r_witness, hR, h_uniform_bound, hcons⟩ := telescoping_and_valuation_sums.uniform_bound_for_field_embeddings finset_insert
  let n_degree_sum : ℕ := 1 + ∑ b, graded_module_and_diophantine_approximation b
  let h_full_equiv : Finset K := Finset.univ.biUnion g_of_b ∪ Finset.univ.image ξ ∪
    Finset.univ.biUnion (fun b => Finset.univ.image fun l => ξ l / ξ b) ∪
    Finset.univ.biUnion (fun b => Finset.univ.image fun i => telescoping_and_valuation_sums.aeval_ratio_substitution ξ σ b i) ∪
    finset_pairs.biUnion fun p => {p.2, Φ.D p.1 p.2 / p.2, Φ.D p.1 p.2}
  have h_j_bound_5 := log_ratio_nonneg k r ι ρ hρ ω K o ξ Φ {p // p ∈ S'} (fun β => β.1.2) (fun β => β.1.1)
    fun β => (Finset.mem_filter.1 β.2).2
  have hsum := gluing_data_structure_derivation_height_main.choice_admissibility.finsum_x (P := fun _ => _) (Finset.range N) fun _ _ => h_j_bound_5
  refine ⟨N, hsum.mono h_full_equiv 0 fun d => ⟨d * (Real.log (n_degree_sum * r_witness) + Real.log R), ?_⟩⟩
  intro F _ _ hd z hz hk t ⟨T, ht⟩
  have h_z_mem : ∀ b (hb : ξ b ≠ 0), ∀ g ∈ 𝒢 b hb, g ∈ z.A := fun b hb g hg =>
    hz g (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, by rw [show g_of_b b = 𝒢 b hb from dif_pos hb]; exact hg⟩)))))
  have ratio_in_z_a : ∀ b l, ξ l / ξ b ∈ z.A := fun b l =>
    hz _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, Finset.mem_image_of_mem (fun l => ξ l / ξ b) (Finset.mem_univ l)⟩))))
  have h_transition_in_set : ∀ b i, telescoping_and_valuation_sums.aeval_ratio_substitution ξ σ b i ∈ z.A := fun b i =>
    hz _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _,
      Finset.mem_image_of_mem (fun i => telescoping_and_valuation_sums.aeval_ratio_substitution ξ σ b i) (Finset.mem_univ i)⟩)))
  have h_div_in_set_2 : ∀ p ∈ finset_pairs, p.2 ∈ z.A ∧ Φ.D p.1 p.2 / p.2 ∈ z.A ∧ Φ.D p.1 p.2 ∈ z.A := fun p hp =>
    ⟨hz _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨p, hp, by simp⟩)),
      hz _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨p, hp, by simp⟩)),
      hz _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨p, hp, by simp⟩))⟩
  have h_pair_in_set : ∀ b (hb : ξ b ≠ 0), ∀ y ∈ Y b hb, (b, y) ∈ finset_indices := fun b hb y hy =>
    Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, by
      rw [show field_bound_b_exponential b = Y b hb from dif_pos hb]; exact Finset.mem_image_of_mem _ hy⟩
  have h_step_family : ∀ q ∈ finset_indices, ∀ p ∈ telescoping_and_valuation_sums.step_family Φ q.2.2 (telescoping_and_valuation_sums.aeval_ratio_substitution ξ σ q.1 q.2.1),
      p ∈ finset_pairs := fun q hq p hp => Finset.mem_biUnion.2 ⟨q, hq, List.mem_toFinset.2 hp⟩
  let φ : k →+* F :=
    { toFun := fun c => z.val (algebraMap k K c)
      map_one' := by rw [map_one, z.valuation_preserves_one_algebraic_independence_derivations_2]
      map_mul' := fun a b => by rw [map_mul, z.valuation_preserves_multiplication_algebraic_independence_derivations_2 (hk a) (hk b)]
      map_zero' := by rw [map_zero, z.valuation_zero_maps_zero]
      map_add' := fun a b => by rw [map_add, z.val_additive_on_A_height_and_valuation_bounds (hk a) (hk b)] }
  have key : ∀ (f : F → ℝ) (v : AbsoluteValue F ℝ), (∀ x, f x = v x) → ∀ μ : ℝ, 1 ≤ μ →
      (∀ c ∈ finset_insert, f (z.val (algebraMap k K c)) ≤ μ) →
      ∃ L : List {p // p ∈ S'}, L.length ≤ N ∧
        Real.log ((⨆ l, f (z.val (ξ l))) ^ e / ⨆ i, f (z.val (aeval ξ (σ i)))) ≤
          (L.map fun β => Real.log (f (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum + Real.log (n_degree_sum * μ) ∧
        (IsNonarchimedean v → Real.log ((⨆ l, f (z.val (ξ l))) ^ e / ⨆ i, f (z.val (aeval ξ (σ i)))) ≤
          (L.map fun β => Real.log (f (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum + Real.log μ) := by
    intro f v hf μ hμ hc
    obtain rfl : f = ⇑v := funext hf
    obtain ⟨b, -, hbmax⟩ := Finset.exists_max_image Finset.univ (fun l => v (z.val (ξ l))) Finset.univ_nonempty
    have house_one_le_one_house_function_and_theta_polynomials : v (z.val (ξ o)) = 1 := by rw [Φ.rename_to_expanded_vars_extension_existence_and_growth_bounds.2.1, z.valuation_preserves_one_algebraic_independence_derivations_2, map_one]
    have corollary_Q : z.val (ξ b) ≠ 0 := fun h => by
      have := hbmax o (Finset.mem_univ _)
      rw [house_one_le_one_house_function_and_theta_polynomials, h, map_zero] at this
      linarith
    have bound_le_t := telescoping_and_valuation_sums.nonzero_val_implies_membership z corollary_Q
    have tail_in_ball : ξ b ≠ 0 := fun h => corollary_Q (by rw [h, z.valuation_zero_maps_zero])
    have hX := v.pos corollary_Q
    have h_ratio_in_oval : ∀ l, v (z.val (ξ l / ξ b)) ≤ 1 := fun l => by
      have h := z.valuation_preserves_multiplication_algebraic_independence_derivations_2 (ratio_in_z_a b l) bound_le_t
      rw [div_mul_cancel₀ _ tail_in_ball] at h
      have := hbmax l (Finset.mem_univ _)
      rw [h, map_mul] at this
      nlinarith
    have hcs : ∀ c ∈ cs b tail_in_ball, v (z.val (algebraMap k K c)) ≤ μ := fun c hc' =>
      hc c (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, by
        rw [show support_finset_2 b = cs b tail_in_ball from dif_pos tail_in_ball]; exact hc'⟩))
    obtain ⟨y, term_emchir, hy1, hy2⟩ := hY b tail_in_ball F z (h_z_mem b tail_in_ball) hk v μ hμ hcs h_ratio_in_oval
    have hq := h_pair_in_set b tail_in_ball y term_emchir
    have is_integral_y := fun p hp => h_div_in_set_2 p (h_step_family (b, y) hq p hp)
    have h_val_nonzero : z.val (telescoping_and_valuation_sums.compose_derivations_linear_map Φ y.2 (telescoping_and_valuation_sums.aeval_ratio_substitution ξ σ b y.1)) ≠ 0 := fun h => by
      rw [h, map_zero, mul_zero] at hy1
      linarith
    obtain ⟨hD, -, -⟩ := telescoping_and_valuation_sums.telescope Φ z v y.2 _ is_integral_y h_val_nonzero
    have image_in_v : ∀ p ∈ telescoping_and_valuation_sums.step_family Φ y.2 (telescoping_and_valuation_sums.aeval_ratio_substitution ξ σ b y.1), p ∈ S' := fun p hp =>
      Finset.mem_filter.2 ⟨h_step_family (b, y) hq p hp, hD p hp⟩
    obtain ⟨L, hL⟩ := telescoping_and_valuation_sums.list_subtype_lift _ image_in_v
    have log_sum_eq : (L.map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum =
        ((telescoping_and_valuation_sums.step_family Φ y.2 (telescoping_and_valuation_sums.aeval_ratio_substitution ξ σ b y.1)).map
          fun p => Real.log (v (z.val (Φ.D p.1 p.2 / p.2)))).sum := by
      rw [← hL, List.map_map]
      rfl
    refine ⟨L, ?_, ?_, ?_⟩
    · rw [← List.length_map (f := Subtype.val), hL, telescoping_and_valuation_sums.build_indexed_pair_list_length]
      exact Finset.single_le_sum (f := fun p : Fin (r + 1) × (ι' × List (Fin Φ.n)) => p.2.2.length)
        (fun _ _ => Nat.zero_le _) hq
    · rw [log_sum_eq]
      have place_log_norm_bound : (M b tail_in_ball : ℝ) ≤ n_degree_sum := by
        have h1 := Finset.single_le_sum (f := graded_module_and_diophantine_approximation) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
        rw [show graded_module_and_diophantine_approximation b = M b tail_in_ball from dif_pos tail_in_ball] at h1
        have : M b tail_in_ball ≤ n_degree_sum := by show M b tail_in_ball ≤ 1 + ∑ b, graded_module_and_diophantine_approximation b; omega
        exact_mod_cast this
      have hpos : 0 < (M b tail_in_ball : ℝ) * μ := by
        by_contra h
        push_neg at h
        nlinarith [v.pos h_val_nonzero]
      have := telescoping_and_valuation_sums.log_sup_bound_telescoping Φ σ hσ z v b (fun l => hbmax l (Finset.mem_univ l)) corollary_Q y (h_transition_in_set b y.1)
        is_integral_y hy1
      have nonvanishing_log_representation : Real.log ((M b tail_in_ball : ℝ) * μ) ≤ Real.log ((n_degree_sum : ℝ) * μ) :=
        Real.log_le_log hpos (mul_le_mul_of_nonneg_right place_log_norm_bound (by linarith))
      linarith
    · intro hnon
      rw [log_sum_eq]
      exact telescoping_and_valuation_sums.log_sup_bound_telescoping Φ σ hσ z v b (fun l => hbmax l (Finset.mem_univ l)) corollary_Q y (h_transition_in_set b y.1)
        is_integral_y (hy2 hnon)
  have hinf : ∀ v : InfinitePlace F, ∃ L : List {p // p ∈ S'}, L.length ≤ N ∧
      Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) ≤
        (L.map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum + Real.log (n_degree_sum * r_witness) := fun v =>
    let ⟨L, hL, h1, _⟩ := key v v.1 (fun _ => rfl) r_witness h_uniform_bound fun c hc => (hcons F φ).2 v c hc
    ⟨L, hL, h1⟩
  have hfin : ∀ w : FinitePlace F, ∃ L : List {p // p ∈ S'}, L.length ≤ N ∧
      Real.log ((⨆ l, w (z.val (ξ l))) ^ e / ⨆ i, w (z.val (aeval ξ (σ i)))) ≤
        (L.map fun β => Real.log (w (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum - Real.log (w (R : F)) := by
    intro w
    have h_r_nonneg : 0 < w (R : F) := FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 hR.ne')
    have hR1 : w (R : F) ≤ 1 := by
      have := (hcons F φ).1 w 1 (Finset.mem_insert_self _ _)
      rwa [map_one, map_one, one_mul] at this
    obtain ⟨L, hL, -, h2⟩ := key w w.1 (fun _ => rfl) (1 / w (R : F)) (by rw [le_div_iff₀ h_r_nonneg]; linarith)
      (fun c hc => by rw [le_div_iff₀ h_r_nonneg]; exact (hcons F φ).1 w c hc)
    refine ⟨L, hL, ?_⟩
    have := h2 fun x y => w.add_le x y
    rwa [one_div, Real.log_inv, ← sub_eq_add_neg] at this
  choose alternating_form_structure h_analytic_on_ball using hinf
  choose sum_type_with_bool_pair h_good_structure_bound using hfin
  let pair_element : Option {p // p ∈ S'} → F := fun β => β.elim 1 fun β => z.val (Φ.D β.1.1 β.1.2 / β.1.2)
  let psi_alpha : Option {p // p ∈ S'} → Unit → F := fun β _ => β.elim 1 fun β => z.val β.1.2
  let a : ℕ → InfinitePlace F → Option {p // p ∈ S'} := fun s v => (alternating_form_structure v)[s]?
  let tower_function_growth_tower_construction : ℕ → FinitePlace F → Option {p // p ∈ S'} := fun s w => if w ∈ T then (sum_type_with_bool_pair w)[s]? else none
  let fs : ℕ → ℝ := fun s => bounded_height_framework.V.height_sum_diophantine_approximation_framework_2_2 pair_element psi_alpha (a s) (tower_function_growth_tower_construction s)
  refine ⟨∑ s ∈ Finset.range N, fs s, ⟨fs, fun s _ => ⟨a s, tower_function_growth_tower_construction s, rfl⟩, le_rfl⟩, ?_⟩
  have hs : ∀ s, ∑ v : InfinitePlace F, (v.mult : ℝ) *
        (((alternating_form_structure v)[s]?).map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).getD 0 +
      ∑ w ∈ T, ((((sum_type_with_bool_pair w)[s]?).map fun β => Real.log (w (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).getD 0 -
        (((sum_type_with_bool_pair w)[s]?).map fun _ => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)).getD 0) ≤ fs s := by
    intro s
    simp only [fs, bounded_height_framework.V.height_sum_diophantine_approximation_framework_2_2]
    refine add_le_add (le_of_eq (Finset.sum_congr rfl fun v _ => ?_)) ?_
    · congr 1
      cases h : (alternating_form_structure v)[s]? <;> simp [a, pair_element, h]
    · rw [finsum_eq_sum_of_support_subset _ (s := T) ?_]
      · refine Finset.sum_le_sum fun w hw => ?_
        have no_w_ne_one := Real.log_natCast_nonneg (Ideal.absNorm w.maximalIdeal.asIdeal)
        cases h : (sum_type_with_bool_pair w)[s]? with
        | none => simp [tower_function_growth_tower_construction, hw, h, pair_element, psi_alpha]
        | some β =>
          simp only [tower_function_growth_tower_construction, if_pos hw, h, pair_element, psi_alpha, Option.map_some, Option.getD_some, Option.elim_some]
          split_ifs <;> linarith
      · refine Function.support_subset_iff'.2 fun w hT => ?_
        simp only [tower_function_growth_tower_construction, if_neg (show w ∉ T from hT)]
        simp only [pair_element, psi_alpha, Option.elim_none, map_one, Real.log_one, ne_eq, not_true_eq_false, exists_const,
          if_false, sub_zero]
  have e1 : ∑ s ∈ Finset.range N, ∑ v : InfinitePlace F, (v.mult : ℝ) *
        (((alternating_form_structure v)[s]?).map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).getD 0 =
      ∑ v : InfinitePlace F, (v.mult : ℝ) *
        ((alternating_form_structure v).map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => by rw [← Finset.mul_sum, telescoping_and_valuation_sums.range_sum_extends_list_sum _ _ (h_analytic_on_ball v).1]
  have e2 : ∑ s ∈ Finset.range N, ∑ w ∈ T,
        ((((sum_type_with_bool_pair w)[s]?).map fun β => Real.log (w (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).getD 0 -
          (((sum_type_with_bool_pair w)[s]?).map fun _ => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)).getD 0) =
      ∑ w ∈ T, (((sum_type_with_bool_pair w).map fun β => Real.log (w (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum -
        (sum_type_with_bool_pair w).length * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_sub_distrib, telescoping_and_valuation_sums.range_sum_extends_list_sum _ _ (h_good_structure_bound w).1,
      telescoping_and_valuation_sums.range_sum_extends_list_sum _ _ (h_good_structure_bound w).1]
    simp
  have h_sum_places : ∑ v : InfinitePlace F, (v.mult : ℝ) *
        ((alternating_form_structure v).map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum +
      ∑ w ∈ T, (((sum_type_with_bool_pair w).map fun β => Real.log (w (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum -
        (sum_type_with_bool_pair w).length * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤ ∑ s ∈ Finset.range N, fs s := by
    rw [← e1, ← e2, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun s _ => hs s
  have h_nonzero_conductor : ∑ v : InfinitePlace F, (v.mult : ℝ) = d := by
    rw [← hd]
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hI : ∑ v : InfinitePlace F, (v.mult : ℝ) *
        Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) *
        ((alternating_form_structure v).map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum + d * Real.log (n_degree_sum * r_witness) := by
    rw [← h_nonzero_conductor, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (h_analytic_on_ball v).2 (Nat.cast_nonneg _)
  have hF : ∑ w ∈ T, (Real.log ((⨆ l, w (z.val (ξ l))) ^ e / ⨆ i, w (z.val (aeval ξ (σ i)))) -
        N * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤
      ∑ w ∈ T, (((sum_type_with_bool_pair w).map fun β => Real.log (w (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum -
        (sum_type_with_bool_pair w).length * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) +
      ∑ w ∈ T, -Real.log (w (R : F)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have h1 := (h_good_structure_bound w).2
    have h2 : ((sum_type_with_bool_pair w).length : ℝ) * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤
        N * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (h_good_structure_bound w).1) (Real.log_natCast_nonneg _)
    linarith
  have h_card_bound_32 := telescoping_and_valuation_sums.sum_log_bound_height_function_valuation_bounds hR T
  rw [hd] at h_card_bound_32
  have hc0 : 0 ≤ Real.log (n_degree_sum * r_witness) + Real.log R := by
    have h1 : (1 : ℝ) ≤ n_degree_sum := by exact_mod_cast (show 1 ≤ n_degree_sum by omega)
    have := Real.log_nonneg (one_le_mul_of_one_le_of_one_le h1 h_uniform_bound)
    linarith [Real.log_natCast_nonneg R]
  have complexification_tensor_lift := gluing_data_structure_derivation_height_main.log_discriminant_bound_good_points_derivations F
  have hlast : (d : ℝ) * (Real.log (n_degree_sum * r_witness) + Real.log R) ≤
      d * (Real.log (n_degree_sum * r_witness) + Real.log R) * (1 + Real.log |(discr F : ℝ)|) :=
    le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg d) hc0) complexification_tensor_lift
  rw [ht]
  nlinarith [hI, hF, h_sum_places, h_card_bound_32, hlast]

end valuation_height_bounds_4.derivation_height_main
