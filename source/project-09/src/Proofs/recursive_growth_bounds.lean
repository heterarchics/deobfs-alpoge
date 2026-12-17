module
public import Proofs.height_reduction_transfer

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.dual_extension_main_theorem
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module

variable {G : ℕ → ℕ}

private lemma growth_lower_bound_height_reduction_main_theorem (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : 3 * b + 3 ≤ G b :=
  calc 3 * b + 3 ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

private lemma iterate_monotone_teichmuller_lift_construction_3 (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le
    (fun b ↦ show b ≤ G b by have := growth_lower_bound_height_reduction_main_theorem hG b; omega) h b

private lemma sum_bound_by_iterate (hG : good_function_structure_probabilistic_independence_bounds G) {x y n b : ℕ} (hx : x ≤ G^[n] b)
    (hy : y ≤ G^[n] b) : x + y ≤ G^[n + 1] b := by
  rw [Function.iterate_succ_apply']
  have := growth_lower_bound_height_reduction_main_theorem hG (G^[n] b)
  omega

private def recursive_growth_sequence (G : ℕ → ℕ) (E d : ℕ) : ℕ → ℕ
  | 0 => 1
  | s + 1 => G (E + d + recursive_growth_sequence G E d s)

private lemma recursive_sequence_positive (hG : good_function_structure_probabilistic_independence_bounds G) (E d s : ℕ) : 0 < recursive_growth_sequence G E d s := by
  cases s with
  | zero => exact Nat.one_pos
  | succ s =>
    change 0 < G (E + d + recursive_growth_sequence G E d s)
    have := growth_lower_bound_height_reduction_main_theorem hG (E + d + recursive_growth_sequence G E d s)
    omega

private lemma recursive_sequence_monotone (hG : good_function_structure_probabilistic_independence_bounds G) (E d : ℕ) : Monotone (recursive_growth_sequence G E d) :=
  monotone_nat_of_le_succ fun s ↦ show recursive_growth_sequence G E d s ≤ G (E + d + recursive_growth_sequence G E d s) by
    have := growth_lower_bound_height_reduction_main_theorem hG (E + d + recursive_growth_sequence G E d s)
    omega

private lemma recursive_sequence_iterate_bound (hG : good_function_structure_probabilistic_independence_bounds G) {E d B N : ℕ} (hE : E + d + 1 ≤ G^[N] B) (s : ℕ) :
    E + d + recursive_growth_sequence G E d s ≤ G^[N + 2 * s] B := by
  induction s with
  | zero => simpa [recursive_growth_sequence] using hE
  | succ s ih =>
    have h₁ : G (E + d + recursive_growth_sequence G E d s) ≤ G^[N + 2 * s + 1] B := by
      rw [Function.iterate_succ_apply']
      exact hG.1 ih
    have h₂ : E + d ≤ G^[N + 2 * s + 1] B :=
      (Nat.le_add_right _ _).trans (ih.trans (iterate_monotone_teichmuller_lift_construction_3 hG (by omega) B))
    rw [show N + 2 * (s + 1) = N + 2 * s + 1 + 1 by ring]
    exact sum_bound_by_iterate hG h₂ h₁

private lemma recursive_sequence_dominated_by_G_prime {G' : ℕ → ℕ} (left_kernel_of_one_minus_eps : level_relation 1 G G') {K g d : ℕ} (hK : K ≤ g) :
    recursive_growth_sequence G (G^[K + 1] g) d (K + 1) ≤ G' (g + d) := by
  have hG := left_kernel_of_one_minus_eps.1
  have h₀ := growth_lower_bound_height_reduction_main_theorem hG (g + d)
  have h₁ : G^[K + 1] g ≤ G^[K + 1] (g + d) := hG.1.iterate _ (Nat.le_add_right g d)
  have h₂ : G (g + d) ≤ G^[K + 1] (g + d) := iterate_monotone_teichmuller_lift_construction_3 hG (by omega : 1 ≤ K + 1) _
  have hE : G^[K + 1] g + d + 1 ≤ G^[K + 1 + 1] (g + d) := by
    rw [add_assoc]
    exact sum_bound_by_iterate hG h₁ (by omega)
  have h₃ : G (g + d) ≤ G^[99] (g + d) := iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num : 1 ≤ 99) _
  calc recursive_growth_sequence G (G^[K + 1] g) d (K + 1)
      = G (G^[K + 1] g + d + recursive_growth_sequence G (G^[K + 1] g) d K) := rfl
    _ ≤ G (G^[K + 1 + 1 + 2 * K] (g + d)) := hG.1 (recursive_sequence_iterate_bound hG hE K)
    _ = G^[K + 1 + 1 + 2 * K + 1] (g + d) := (Function.iterate_succ_apply' G _ _).symm
    _ ≤ G^[G^[99] (g + d)] (g + d) := iterate_monotone_teichmuller_lift_construction_3 hG (by omega) _
    _ ≤ G' (g + d) := left_kernel_of_one_minus_eps.2 _

private lemma poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : main_estimates_and_descent g P)
    (hg : g ≤ g') : main_estimates_and_descent g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private lemma eval_vanishes_monotone {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F}
    (h : has_small_degree_annihilator e t) (he : e ≤ e') : has_small_degree_annihilator e' t := by
  obtain ⟨H, h₀, hb, hz⟩ := h
  exact ⟨H, h₀, poly_degree_monotone_algebraic_independence_bounding hb he, hz⟩

private lemma condition_monotone_in_a {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F]
    [NumberField F] {x : ι → F} {v : σ → ι → F} {g a : ℕ} (h : height_bound_condition_height_bound_generator_system g x v) (hga : g ≤ a) :
    height_bound_condition_height_bound_generator_system a x v := by
  obtain ⟨α, β, hα, hβ, hlt⟩ := h
  refine ⟨α, β, hα, hβ, lt_of_le_of_lt ?_ hlt⟩
  have hsum : 0 ≤ ∑ l, logHeight₁ (x l) := Finset.sum_nonneg fun l _ ↦ zero_le_logHeight₁ (x l)
  gcongr

private def trivial_structure_instance (σ : Type) [Fintype σ] : galois_descent_data_galois_descent_heights σ where
  γ := Empty
  U := ∅
  H := Empty.elim
  T := Finset.univ
  R := fun _ ↦ 0

private lemma trivial_instance_satisfies_height_reduction_main_theorem_2 (σ : Type) [Fintype σ] (g : ℕ) : (trivial_structure_instance σ).bounded_complexity_framework g :=
  ⟨(Fintype.card_eq_zero_iff.mpr ⟨nofun⟩).trans_le (Nat.zero_le g), nofun,
    fun _ ↦ by simp [trivial_structure_instance, main_estimates_and_descent]⟩

private lemma trivial_instance_satisfies_height_reduction_main_theorem_3 {σ F : Type} [Fintype σ] [Field F] (t : σ → F) :
    (trivial_structure_instance σ).extended_graph_type Empty.elim t :=
  ⟨⟨nofun, fun _ _ _ ↦ funext nofun⟩,
    ⟨fun i hi ↦ absurd (Finset.mem_univ i) hi,
      fun _ boolean_component_weight _ ↦ funext fun l ↦ boolean_component_weight l (Finset.mem_univ l)⟩⟩

theorem graph_property_forward_main : graph_property_forward_height_reduction_main_theorem_2 := by
  intro G G' left_kernel_of_one_minus_eps level g σ ν _ _ _ _ ρ hcard hρ F _ _ x v hx h_zero_condition h_det_norm_lower_bound
  have hG := left_kernel_of_one_minus_eps.1
  obtain ⟨K, hK⟩ : ∃ K, Fintype.card σ = K := ⟨_, rfl⟩
  have d_k_le_g : K ≤ g := by
    have : Fintype.card (σ ⊕ ν) = Fintype.card σ + Fintype.card ν := Fintype.card_sum
    omega
  obtain ⟨E, hE⟩ : ∃ E, G^[K + 1] g = E := ⟨_, rfl⟩
  have h_lt_two_pow : E ≤ G' g := by
    have h₁ := growth_lower_bound_height_reduction_main_theorem hG g
    have h₂ : G g ≤ G^[99] g := iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num : 1 ≤ 99) g
    rw [← hE]
    exact (iterate_monotone_teichmuller_lift_construction_3 hG (by omega : K + 1 ≤ G^[99] g) g).trans (left_kernel_of_one_minus_eps.2 g)
  have nonvanishing_log_representation : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg this]
  have hsucc : ∀ s, recursive_growth_sequence G E (finrank ℚ F) (s + 1) =
      G (E + finrank ℚ F + recursive_growth_sequence G E (finrank ℚ F) s) := fun _ ↦ rfl
  have hpos := recursive_sequence_positive hG E (finrank ℚ F)
  have hmono := recursive_sequence_monotone hG E (finrank ℚ F)
  have htop : recursive_growth_sequence G E (finrank ℚ F) (K + 1) ≤ G' (g + finrank ℚ F) := by
    rw [← hE]
    exact recursive_sequence_dominated_by_G_prime left_kernel_of_one_minus_eps d_k_le_g
  generalize recursive_growth_sequence G E (finrank ℚ F) = m at hsucc hpos hmono htop
  have step : ∀ s a (S : galois_descent_data_galois_descent_heights σ) (c : S.γ → F), s ≤ K → g ≤ a → G^[s + 1] a ≤ E → S.bounded_complexity_framework a →
      S.extended_graph_type c (x ∘ .inl) → (∀ j, (m (s + 1) : ℝ) * ht (c j) ≤ ∑ l, ht (x l)) →
      has_small_degree_annihilator (G' g) (x ∘ .inl) ∨ ∃ (S' : galois_descent_data_galois_descent_heights σ) (c' : S'.γ → F), S'.bounded_complexity_framework (G a) ∧
        S'.extended_graph_type c' (x ∘ .inl) ∧ (∀ j, (m s : ℝ) * ht (c' j) ≤ ∑ l, ht (x l)) ∧
        S'.T.card < S.T.card := by
    intro s a S c hs hga h_root_set hS hc h_deg
    rw [hsucc] at h_deg
    have hm : (0 : ℝ) < m s := by exact_mod_cast hpos s
    have h_coeff_eq : a ≤ E := (iterate_monotone_teichmuller_lift_construction_3 hG (Nat.zero_le _) a).trans h_root_set
    have hr : (1 : ℝ) ≤ ((E + finrank ℚ F + m s : ℕ) : ℝ) * (1 / m s) := by
      rw [mul_one_div, one_le_div hm]
      exact_mod_cast Nat.le_add_left _ _
    have hdisc : (G (E + finrank ℚ F + m s) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
        ∑ l, ht (x l) := by
      refine (mul_le_mul_of_nonneg_right ?_ nonvanishing_log_representation).trans h_det_norm_lower_bound
      rw [← hsucc]
      exact_mod_cast (hmono (by omega : s + 1 ≤ K + 1)).trans htop
    rcases level a σ ν ρ S (by omega) (fun i ↦ poly_degree_monotone_algebraic_independence_bounding (hρ i) hga) hS F
        (E + finrank ℚ F + m s) (1 / m s) (by omega) hr x v c hx hc (condition_monotone_in_a h_zero_condition hga)
        hdisc h_deg with h | ⟨S', c', hS', hc', h_approx_bound_10, hT⟩
    · exact .inl (eval_vanishes_monotone h
        ((iterate_monotone_teichmuller_lift_construction_3 hG (by omega : 1 ≤ s + 1) a).trans (h_root_set.trans h_lt_two_pow)))
    · refine .inr ⟨S', c', hS', hc', fun j ↦ ?_, hT⟩
      calc (m s : ℝ) * ht (c' j) ≤ m s * (1 / m s * ∑ l, ht (x l)) := by gcongr; exact h_approx_bound_10 j
        _ = ∑ l, ht (x l) := by field_simp
  have key : ∀ s a (S : galois_descent_data_galois_descent_heights σ) (c : S.γ → F), S.T.card ≤ s → s ≤ K → g ≤ a →
      G^[s + 1] a ≤ E → S.bounded_complexity_framework a → S.extended_graph_type c (x ∘ .inl) →
      (∀ j, (m (s + 1) : ℝ) * ht (c j) ≤ ∑ l, ht (x l)) → has_small_degree_annihilator (G' g) (x ∘ .inl) := by
    intro s
    induction s with
    | zero =>
      intro a S c hT hs hga h_root_set hS hc h_deg
      obtain h | ⟨S', c', -, -, -, hT'⟩ := step 0 a S c hs hga h_root_set hS hc h_deg
      · exact h
      · omega
    | succ s ih =>
      intro a S c hT hs hga h_root_set hS hc h_deg
      obtain h | ⟨S', c', hS', hc', h_approx_bound_10, hT'⟩ := step (s + 1) a S c hs hga h_root_set hS hc h_deg
      · exact h
      rw [Function.iterate_succ_apply] at h_root_set
      have := growth_lower_bound_height_reduction_main_theorem hG a
      exact ih (G a) S' c' (by omega) (by omega) (by omega) h_root_set hS' hc' h_approx_bound_10
  exact key K g (trivial_structure_instance σ) Empty.elim (by rw [← hK]; exact Finset.card_le_univ _) le_rfl
    le_rfl hE.le (trivial_instance_satisfies_height_reduction_main_theorem_2 σ g) (trivial_instance_satisfies_height_reduction_main_theorem_3 _) nofun

end bounded_height_framework.V.algebraic_independence_bounding.dual_extension_main_theorem
