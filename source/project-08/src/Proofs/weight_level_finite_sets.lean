module
public import Proofs.finsupp_weight_filtration

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.bounded_pole_structure
open MvPolynomial valuation_weight_filtration entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions finsupp_weight_filtration

namespace residue_map_valuation_subring
variable (p : ℕ) [Fact p.Prime] {s : ℕ} (m l c w₀ : ℕ)

theorem finite_weight_level_set (y : ℕ) : {b : Fin s × Fin m →₀ ℕ | bounded_weight_condition_witt_verschiebung_filtration p l y w₀ b ∧ ¬ bounded_weight_condition_witt_verschiebung_filtration p l (y - 1) w₀ b}.Finite :=
  (bounded_weight_set_finite_partition_series_bounds s m w₀).subset fun _ h => h.1.2.1

theorem finite_weight_bounded_set (e : (Fin s → ℤ) × Fin s) : {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b ≤ w₀ ∧
    (l + c + ∑ i, (e.1 i).natAbs) * p ^ m < Finsupp.weight (weight_exponent p e.2) b}.Finite :=
  (bounded_weight_set_finite_partition_series_bounds s m w₀).subset fun _ h => h.1

def approximation_convergence (s : ℕ) : Finset (Σ _ : ℕ, Fin s × Fin m →₀ ℕ) :=
  (Finset.Ioc c (w₀ + l)).sigma fun y => (finite_weight_level_set p m l w₀ y).toFinset

def box (s w₀ : ℕ) : Finset (Fin s → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(w₀ : ℤ)) w₀

def sigma_type_weight_level_sets (s : ℕ) : Finset (Σ _ : (Fin s → ℤ) × Fin s, Fin s × Fin m →₀ ℕ) :=
  (box s w₀ ×ˢ Finset.univ).sigma fun e => (finite_weight_bounded_set p m l c w₀ e).toFinset

variable {m l c w₀}

theorem box_mem_iff {e : Fin s → ℤ} {i₀ : Fin s} {b : Fin s × Fin m →₀ ℕ} (hb : Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b ≤ w₀)
    (h : (l + c + ∑ i, (e i).natAbs) * p ^ m < Finsupp.weight (weight_exponent p i₀) b) : e ∈ box s w₀ := by
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
  have h₁ := (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos m)).trans_lt
    (h.trans_le ((finsupp_weight_monotone_in_weight (slice_weight_le_total_weight i₀) b).trans hb))
  have h₂ := Finset.single_le_sum (f := fun i => (e i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

theorem sum_reindex_by_cardinality (F : ℕ → ℕ) : ∑ x ∈ approximation_convergence p m l c w₀ s, F x.1 =
    ∑ᶠ (y : ℕ) (_ : c < y), {b : Fin s × Fin m →₀ ℕ | bounded_weight_condition_witt_verschiebung_filtration p l y w₀ b ∧ ¬ bounded_weight_condition_witt_verschiebung_filtration p l (y - 1) w₀ b}.ncard * F y := by
  rw [finsum_cond_eq_sum_of_cond_iff (t := Finset.Ioc c (w₀ + l)), approximation_convergence, Finset.sum_sigma]
  · exact Finset.sum_congr rfl fun y _ => by
      rw [Set.ncard_eq_toFinset_card _ (finite_weight_level_set p m l w₀ y), ← smul_eq_mul, ← Finset.sum_const]
  · intro y hy
    obtain ⟨b, hb, hb'⟩ := Set.nonempty_of_ncard_ne_zero (left_ne_zero_of_mul hy)
    refine ⟨fun h => Finset.mem_Ioc.2 ⟨h, ?_⟩, fun h => (Finset.mem_Ioc.1 h).1⟩
    by_contra hle
    exact hb' (monotone_in_y_finsupp_weight_filtration p l (by omega) (holds_at_weight_bound p l hb.2.1))

theorem sum_sigma_constant (F : ℕ) : ∑ _x ∈ sigma_type_weight_level_sets p m l c w₀ s, F =
    ∑ᶠ (e : Fin s → ℤ) (i₀ : Fin s), {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b ≤ w₀ ∧
      (l + c + ∑ i, (e i).natAbs) * p ^ m < Finsupp.weight (weight_exponent p i₀) b}.ncard * F := by
  simp only [finsum_eq_sum_of_fintype]
  rw [finsum_eq_sum_of_support_subset (s := box s w₀), sigma_type_weight_level_sets, Finset.sum_sigma, Finset.sum_product]
  · exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => by
      rw [Set.ncard_eq_toFinset_card _ (finite_weight_bounded_set p m l c w₀ (e, i)), Finset.sum_const, smul_eq_mul]
  · intro e he
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    obtain ⟨b, hb, hb'⟩ := Set.nonempty_of_ncard_ne_zero (left_ne_zero_of_mul hi)
    exact box_mem_iff p hb hb'

end residue_map_valuation_subring
open residue_map_valuation_subring

theorem main_result_prime_field_witt_verschiebung_filtration : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], main_theorem_hypotheses_witt_verschiebung_filtration p K := by
  classical
  intro p _ K _ _ h_intro_3 intro_hypothesis_11 hLog h_bound_16 h_param_7 transfer_equiv computable_expression s g H l c' B R _ _ _ Φ 𝒯 hs hg hH hp hc m c
  have hB : 0 < Fintype.card B := Fintype.card_pos_iff.2 ⟨𝒯.root⟩
  obtain ⟨w₀, hw⟩ := h_param_7 s g (Fintype.card B * H) l c' hs hg (Nat.mul_pos hB hH) hp (by rwa [← mul_assoc])
  have c0 : 0 < c := by
    refine Nat.mul_pos four_pos (Nat.pos_of_ne_zero fun h => ?_)
    rw [h, pow_zero, Nat.lt_one_iff] at hc
    exact absurd hc (by positivity)
  have valuation_subring_integral : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  choose h_complexity_nn height_bound_2 h_sum_eq_9 using fun β h => h_intro_3 s g H m R Φ _ _ (𝒯.E β h) hg
  obtain ⟨η, hη⟩ : ∃ η : B → Fin m → mv_poly_ring_witt_verschiebung_filtration R s m, ∀ β h, η β = h_complexity_nn β h :=
    ⟨fun β => if h : β = 𝒯.root then 0 else h_complexity_nn β h, fun β h => dif_neg h⟩
  have h_bounded_weight_finite : {b : Fin s × Fin m →₀ ℕ | bounded_weight_condition_witt_verschiebung_filtration p l c w₀ b}.Finite := (bounded_weight_set_finite_partition_series_bounds s m w₀).subset fun _ h => h.2.1
  choose L hL using fun β => iterate_is_linear_map 𝒯 η (l * p ^ m) (𝒯.rk β) β
  obtain ⟨E, hE⟩ : ∃ E : B → (h_bounded_weight_finite.toFinset × (Fin s → Fin (p ^ m + 1)) → K) →ₗ[K] mv_poly_ring_witt_verschiebung_filtration R s m, ∀ β u, E β u =
      tree_recursive_polynomial p K 𝒯 η (l * p ^ m) (linear_combination_monomial_eval K h_bounded_weight_finite.toFinset (p ^ m) (𝒯.ξ 𝒯.root) u) (𝒯.rk β) β :=
    ⟨fun β => (L β).restrictScalars K ∘ₗ linear_combination_monomial_eval K h_bounded_weight_finite.toFinset (p ^ m) (𝒯.ξ 𝒯.root), fun β u => (hL β _).symm⟩
  obtain ⟨Z, morphism_evaluation_at_points⟩ : ∃ Z : B → (Fin s → ℤ) × Fin s → mv_poly_ring_witt_verschiebung_filtration R s m →ₗ[R] mv_poly_ring_witt_verschiebung_filtration R s m, ∀ β e Q,
      Z β e Q = frobenius_like_endomorphism_witt_verschiebung_filtration_2 p R m e.1 e.2 (scaled_aeval_transform p (𝒯.ξ β) (𝒯.index_map_x β) (l * p ^ m) Q) :=
    ⟨fun β e => (frobenius_like_endomorphism_witt_verschiebung_filtration_2 p R m e.1 e.2).toLinearMap ∘ₗ LinearMap.mulLeft R (C ((∏ i, 𝒯.index_map_x β i) ^ (l * p ^ m))) ∘ₗ
      (aeval fun v : Fin s × Fin m => (C (𝒯.ξ β v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v : mv_poly_ring_witt_verschiebung_filtration R s m)).toLinearMap, fun _ _ _ => rfl⟩
  let good_function_structure_probabilistic_independence_bounds := fun u β => (∀ b ∈ (E β u).support, bounded_weight_condition_witt_verschiebung_filtration p l c w₀ b) ∧
    ∀ b, (E β u).coeff b ∈ Φ.F (s * p ^ m + 𝒯.rk β * (25 * g * s * c * p ^ m))
  have pre : ∀ u β, (∀ β', 𝒯.rk β' < 𝒯.rk β → good_function_structure_probabilistic_independence_bounds u β') → mv_polynomial_weight_bounded (degree_weight_witt_verschiebung_filtration p) w₀ (E β u) ∧
      (∀ y ≥ c, ∀ b, bounded_weight_condition_witt_verschiebung_filtration p l y w₀ b → (E β u).coeff b ∈ Φ.F (s * p ^ m + 25 * g * s ^ 2 * y * p ^ m)) ∧
      ∀ b, bounded_weight_condition_witt_verschiebung_filtration p l c w₀ b → (E β u).coeff b ∈ Φ.F (s * p ^ m + 𝒯.rk β * (25 * g * s * c * p ^ m)) := by
    intro u β ih
    by_cases h : β = 𝒯.root
    · have co := coeff_in_filtered_subring K Φ h_bounded_weight_finite.toFinset (p ^ m) (fun i => (𝒯.inv 𝒯.root i).2.1) u
      rw [h, hE, iterate_at_root_is_identity]
      exact ⟨fun b hb => (h_bounded_weight_finite.mem_toFinset.1 (not_not.1 fun hA => mem_support_iff.1 hb ((co b).2 hA))).2.1,
        fun y _ b _ => Φ.mono (Nat.le_add_right _ _) (co b).1, fun b _ => Φ.mono (Nat.le_add_right _ _) (co b).1⟩
    · obtain ⟨lt, hi, -⟩ := 𝒯.step β h
      obtain ⟨e1, e2⟩ := intro_hypothesis_11 s H m g l c w₀ _ R Φ (𝒯.pos β) _ _ (η β) _ (M_mul_M_prime_eq_one Φ (𝒯.E β h))
        (mem_F_of_M Φ _ hg) (mem_F_of_M_prime Φ _ hg) (by simpa only [hη β h, hi] using height_bound_2 β h) (ih _ lt).1 (ih _ lt).2
      rw [hE, iterate_at_rank_recursive 𝒯 η _ _ h, ← hE]
      refine ⟨e1, fun y hy b hb => Φ.mono (nat_inequality_bound_25gst (lt.trans_le (𝒯.relfinrank_le_poly_degree β)) hy) (e2 y hy b hb),
        fun b hb => Φ.mono ?_ (e2 c le_rfl b hb)⟩
      rw [add_assoc, ← Nat.succ_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ lt) _
  have good : ∀ u r β, 𝒯.rk β < r → (∀ β', 𝒯.rk β' < r → ∀ x ∈ approximation_convergence p m l c w₀ s, (E β' u).coeff x.2 = 0) → good_function_structure_probabilistic_independence_bounds u β := by
    intro u r
    induction r with
    | zero => exact fun β h => absurd h (Nat.not_lt_zero _)
    | succ r ih =>
      intro β hβ boolean_component_weight
      obtain ⟨p1, -, two_pow_le_ack_three⟩ := pre u β fun β' h => ih β' (by omega) fun β'' h' => boolean_component_weight β'' (by omega)
      have sh : ∀ b ∈ (E β u).support, bounded_weight_condition_witt_verschiebung_filtration p l c w₀ b := fun b hb => by
        by_contra hn
        obtain ⟨y, parameter_y_at_least_one, y2, h_zero_set_cover⟩ := threshold_exists p l (p1 b hb) hn
        exact mem_support_iff.1 hb (boolean_component_weight β hβ ⟨y, b⟩
          (Finset.mem_sigma.2 ⟨Finset.mem_Ioc.2 ⟨parameter_y_at_least_one, y2⟩, (Set.Finite.mem_toFinset _).2 h_zero_set_cover⟩))
      refine ⟨sh, fun b => ?_⟩
      by_cases hb : b ∈ (E β u).support
      · exact two_pow_le_ack_three b (sh b hb)
      · rw [notMem_support_iff.1 hb]
        exact zero_mem _
  have twist := fun u β (h : good_function_structure_probabilistic_independence_bounds u β) => hLog s H m l c w₀ _ R Φ (𝒯.ξ β) (𝒯.index_map_x β) _ (𝒯.inv β) h.1 h.2
  have small : ∀ u β, good_function_structure_probabilistic_independence_bounds u β → ∀ b, (scaled_aeval_transform p (𝒯.ξ β) (𝒯.index_map_x β) (l * p ^ m) (E β u)).coeff b ∈
      Φ.F (27 * g * s ^ 2 * c * p ^ m) := fun u β h b =>
    Φ.mono (nat_inequality_bound_27gscT (𝒯.relfinrank_le_poly_degree β) hs hg c0) ((twist u β h).2.1 b)
  obtain ⟨u, u0, hu⟩ := transfer_equiv _ R (B × (approximation_convergence p m l c w₀ s ⊕ sigma_type_weight_level_sets p m l c w₀ s))
    (fun n => n.2.elim (fun _ => 𝒯.rk n.1) fun _ => s + 1)
    (fun n => n.2.elim (fun x => (lcoeff R x.1.2).restrictScalars K ∘ₗ E n.1)
      fun x => (lcoeff R x.1.2 ∘ₗ Z n.1 x.1.1).restrictScalars K ∘ₗ E n.1)
    (fun n => Φ.F (n.2.elim (fun x => s * p ^ m + 25 * g * s ^ 2 * x.1.1 * p ^ m) fun _ => 27 * g * s ^ 2 * c * p ^ m))
    (fun n => (Φ.fin _).1)
    (by
      rintro ⟨β, x | x⟩ u boolean_component_weight
      · obtain ⟨x1, C0prime_lower_bound⟩ := Finset.mem_sigma.1 x.2
        exact (pre u β fun β' h => good u _ β' h fun β'' h' x hx => boolean_component_weight (β'', .inl ⟨x, hx⟩) h').2.1 _
          (Finset.mem_Ioc.1 x1).1.le _ ((Set.Finite.mem_toFinset _).1 C0prime_lower_bound).1
      · have := (h_bound_16 s m R x.1.1.1 x.1.1.2 _).2.1 _ (small u β (good u (s + 1) β (Nat.lt_succ_of_le (𝒯.relfinrank_le_poly_degree β))
          fun β'' h' x hx => boolean_component_weight (β'', .inl ⟨x, hx⟩) h')) x.1.2
        rwa [← morphism_evaluation_at_points] at this)
    (by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, ← Set.ncard_eq_toFinset_card _ h_bounded_weight_finite]
      refine lt_of_le_of_lt ?_ hw
      rw [← sum_reindex_by_cardinality p fun y => (52 * g * s ^ 2 * y * p ^ m) ^ s, ← sum_sigma_constant p, Fintype.sum_prod_type,
        mul_assoc (Fintype.card B)]
      refine (Finset.sum_le_card_nsmul _ _ _ fun β _ => ?_).trans_eq (smul_eq_mul _ _)
      rw [Fintype.sum_sum_type, mul_add H, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_coe_sort (approximation_convergence p _ l _ w₀ s),
        ← Finset.sum_coe_sort (sigma_type_weight_level_sets p _ l _ w₀ s)]
      refine Nat.add_le_add (Finset.sum_le_sum fun x _ => (Φ.fin _).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)))
        (Finset.sum_le_sum fun x _ => (Φ.fin _).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)))
      · exact nat_inequality_bound_52gsyt hs hg valuation_subring_integral (c0.trans (Finset.mem_Ioc.1 (Finset.mem_sigma.1 x.2).1).1)
      · have : 0 < g * s ^ 2 * c * p ^ m := by positivity
        change 27 * g * s ^ 2 * c * p ^ m + 1 ≤ 52 * g * s ^ 2 * c * p ^ m
        linarith)
  have all : ∀ β, good_function_structure_probabilistic_independence_bounds u β := fun β =>
    good u (s + 1) β (Nat.lt_succ_of_le (𝒯.relfinrank_le_poly_degree β)) fun β' _ x hx => hu (β', .inl ⟨x, hx⟩)
  obtain ⟨⟨a, -⟩, -⟩ := Function.ne_iff.1 u0
  have hw₀ := implies_weight_bound p l (h_bounded_weight_finite.mem_toFinset.1 a.2)
  refine ⟨linear_combination_monomial_map_finsupp_weight_filtration K _ _ u, fun β => scaled_aeval_transform p (𝒯.ξ β) (𝒯.index_map_x β) (l * p ^ m) (E β u), linear_combination_monomial_nonzero_finsupp_weight_filtration K _ _ u0,
    monomial_combination_in_weighted_ideal K p (fun b hb i => ?_) u,
    fun β => ⟨small u β (all β), fun b hb => ((twist u β (all β)).1 b hb).trans hw₀, fun e i₀ b hb => ?_⟩, fun A _ _ z β => ?_⟩
  · have h := (abs_le.1 ((h_bounded_weight_finite.mem_toFinset.1 hb).1 i)).2
    have : ((Finsupp.weight (weight_exponent p i) b : ℕ) : ℤ) ≤ (((l + c) * p ^ m : ℕ) : ℤ) := by
      push_cast
      linarith
    exact_mod_cast this
  · by_contra hlt
    have h₁ := (h_bound_16 s m R e i₀ _).1 _ (twist u β (all β)).1 b hb
    have h₂ := hu (β, .inr ⟨⟨(e, i₀), b⟩, Finset.mem_sigma.2 ⟨Finset.mem_product.2
      ⟨box_mem_iff p h₁ (not_le.1 hlt), Finset.mem_univ _⟩, (Set.Finite.mem_toFinset _).2 ⟨h₁, not_le.1 hlt⟩⟩⟩)
    exact mem_support_iff.1 hb ((congrArg (·.coeff b) (morphism_evaluation_at_points β (e, i₀) (E β u))).symm.trans h₂)
  · rw [ev_eval2_commute K p _ _ (𝒯.ξ 𝒯.root) z.f _ (z.tag_of 𝒯.root),
      computable_expression s g H m (l * p ^ m) B R Φ 𝒯 η (fun β h => by rw [hη β h]; exact h_sum_eq_9 β h) _ A z β, ← hE,
      (twist u β (all β)).2.2 A z.f.toRingHom, map_mul, mul_pow, mul_assoc]
    rfl

end bounded_height_framework.height_bound_implications.bounded_pole_structure
