import Proofs.hypothesis_implication_chain_2
import Proofs.exponentiation_growth_estimates

noncomputable section

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure
open integral_covering_and_lifting integral_covering_and_lifting.hahn_series_coefficient_bounds.ex_iterate_growth_estimates

section Sequence
variable {A : Type} [CommRing A]

private def hahn_series_recursive_coefficient (g : ℕ) (F : ℕ → A⸨X⸩) (v : ℕ → A) (j : ℕ) : A :=
  if j < 4 * g + 2 ∨ g = 0 then v j else
    hahn_series_recursive_coefficient g F v (2 * g) * hahn_series_recursive_coefficient g F v (j - 2 * g) -
      ∑ l : Fin j, (F (2 * g) * F (j - 2 * g)).coeff (-((l : ℕ) : ℤ)) * hahn_series_recursive_coefficient g F v l
termination_by j
decreasing_by all_goals omega

private def hahn_series_ring_homomorphism_map {B : Type} [CommRing B] (ρ : A →+* B) : A⸨X⸩ →+* B⸨X⸩ where
  toFun y := y.map ρ
  map_one' := HahnSeries.map_one ρ.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul (ρ : A →ₙ+* B)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

private theorem hahn_series_map_mul_coeff {B : Type} [CommRing B] (ρ : A →+* B) (y z : A⸨X⸩) (n : ℤ) :
    (y.map ρ * z.map ρ).coeff n = ρ ((y * z).coeff n) := by
  change (hahn_series_ring_homomorphism_map ρ y * hahn_series_ring_homomorphism_map ρ z).coeff n = _
  rw [← map_mul]
  exact HahnSeries.map_coeff _ _ _

private theorem hahn_series_product_vanishing_hahn_series_coefficient_bounds {y z : A⸨X⸩} {a b : ℤ}
    (hy : ∀ n < a, y.coeff n = 0) (hz : ∀ n < b, z.coeff n = 0) : ∀ n < a + b, (y * z).coeff n = 0 := by
  intro n hn
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun nat_log_eval hij => ?_
  simp only [Finset.mem_antidiagonal, HahnSeries.mem_support] at hij
  rcases lt_or_ge nat_log_eval.1 a with h | h
  · rw [hy _ h, zero_mul]
  · rw [hz _ (by omega), mul_zero]

private theorem recursive_coefficient_base_case {g j : ℕ} (F : ℕ → A⸨X⸩) (v : ℕ → A) (h : j < 4 * g + 2 ∨ g = 0) :
    hahn_series_recursive_coefficient g F v j = v j := by
  rw [hahn_series_recursive_coefficient.eq_1 g F v j]
  simp only [h, ↓reduceIte]

private theorem recursive_coefficient_base_case_strict {g j : ℕ} (F : ℕ → A⸨X⸩) (v : ℕ → A) (hj : j < 4 * g + 2) :
    hahn_series_recursive_coefficient g F v j = v j :=
  recursive_coefficient_base_case F v (Or.inl hj)

private theorem seq_split_recurrence {g j : ℕ} (F : ℕ → A⸨X⸩) (v : ℕ → A) (hg : 0 < g) (hj : 4 * g + 2 ≤ j) :
    hahn_series_recursive_coefficient g F v j = hahn_series_recursive_coefficient g F v (2 * g) * hahn_series_recursive_coefficient g F v (j - 2 * g) -
      ∑ l ∈ Finset.range j, (F (2 * g) * F (j - 2 * g)).coeff (-(l : ℤ)) * hahn_series_recursive_coefficient g F v l := by
  have h : ¬(j < 4 * g + 2 ∨ g = 0) := by omega
  rw [hahn_series_recursive_coefficient.eq_1 g F v j]
  simp only [h, ↓reduceIte]
  rw [Fin.sum_univ_eq_sum_range (fun l => (F (2 * g) * F (j - 2 * g)).coeff (-(l : ℤ)) * hahn_series_recursive_coefficient g F v l) j]

private theorem seq_commutes_with_ring_hom {B : Type} [CommRing B] (ρ : A →+* B) (g : ℕ) (F : ℕ → A⸨X⸩) (v : ℕ → A) (j : ℕ) :
    ρ (hahn_series_recursive_coefficient g F v j) = hahn_series_recursive_coefficient g (fun i => (F i).map ρ) (ρ ∘ v) j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases h : j < 4 * g + 2 ∨ g = 0
    · rw [recursive_coefficient_base_case _ _ h, recursive_coefficient_base_case _ _ h]
      rfl
    · have hg : 0 < g := by omega
      have hj : 4 * g + 2 ≤ j := by omega
      rw [seq_split_recurrence _ _        hg hj, seq_split_recurrence _ _ hg hj, map_sub, map_mul, map_sum,
        ih _ (by omega), ih _ (by omega)]
      congr 1
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [map_mul, ih _ (Finset.mem_range.mp hl), hahn_series_map_mul_coeff]

private theorem product_coefficient_expansion {g : ℕ} (C : step_function_structure_matrix_step_filtration_foundations A g) (hE : C.global_zeta_properties) {a b : ℕ} (ha : a ≤ 4 * g + 1)
    (hb : b ≤ 4 * g + 1) (p : ℕ → A) : resolution_approximation_system.gen_element_of_index_schanuel_main_existence p (C.f a * C.f b) =
      ∑ l ∈ Finset.range (8 * g + 3), (C.f a * C.f b).coeff (-(l : ℤ)) * p l := by
  have ideal_restriction_norm_bound : ∀ k : ℕ, ∀ n < -(k : ℤ), (C.f k).coeff n = 0 := fun k n hn => by
    have := hE k (n + k) (by omega)
    simpa [step_function_structure_matrix_step_filtration_foundations.c] using this
  have H_product_rule := hahn_series_product_vanishing_hahn_series_coefficient_bounds (ideal_restriction_norm_bound a) (ideal_restriction_norm_bound b)
  unfold resolution_approximation_system.gen_element_of_index_schanuel_main_existence
  apply finsum_eq_sum_of_support_subset
  intro l hl
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h
  apply hl
  show (C.f a * C.f b).coeff (-(l : ℤ)) * p l = 0
  rw [H_product_rule _ (by omega), zero_mul]

private theorem existence_equiv_coefficient_conditions (h_jacobian_comp : diophantine_height_bounds) {g : ℕ} (hg : 0 < g) (C : step_function_structure_matrix_step_filtration_foundations A g) (hC : C.good_hypotheses)
    (v : Fin (4 * g + 2) → A) :
    (∃ p, resolution_approximation_system.is_cone_point C p ∧ ∀ j, p j.1 = v j) ↔
      (hahn_series_recursive_coefficient g C.f (fun j => if h : j < 4 * g + 2 then v ⟨j, h⟩ else 0) 0 = 1 ∧
        (∀ j ∈ C.cardinality_delta_norm_bounds, hahn_series_recursive_coefficient g C.f (fun j => if h : j < 4 * g + 2 then v ⟨j, h⟩ else 0) j = 0) ∧
        ∀ a ≤ 4 * g + 1, ∀ b ≤ 4 * g + 1,
          hahn_series_recursive_coefficient g C.f (fun j => if h : j < 4 * g + 2 then v ⟨j, h⟩ else 0) a *
            hahn_series_recursive_coefficient g C.f (fun j => if h : j < 4 * g + 2 then v ⟨j, h⟩ else 0) b =
          resolution_approximation_system.gen_element_of_index_schanuel_main_existence (hahn_series_recursive_coefficient g C.f (fun j => if h : j < 4 * g + 2 then v ⟨j, h⟩ else 0)) (C.f a * C.f b)) := by
  set w : ℕ → A := fun j => if h : j < 4 * g + 2 then v ⟨j, h⟩ else 0 with hw
  set q := hahn_series_recursive_coefficient g C.f w with hq
  constructor
  · rintro ⟨p, hp, h_selector_def⟩
    obtain ⟨h0, sieve_nonzero_cond, hrec, hmul⟩ := ((h_jacobian_comp A g C p hg hC).1).mp hp
    have hpq : ∀ j, p j = q j := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        by_cases hj : j < 4 * g + 2
        · rw [hq, recursive_coefficient_base_case_strict _ _ hj, hw]
          simp only [hj, ↓reduceDIte]
          exact h_selector_def ⟨j, hj⟩
        · rw [hrec j (by omega), hq, seq_split_recurrence _ _ hg (by omega), ← hq, ih _ (by omega), ih _ (by omega)]
          congr 1
          exact Finset.sum_congr rfl fun l hl => by rw [ih _ (Finset.mem_range.mp hl)]
    have hpq' : p = q := funext hpq
    subst hpq'
    exact ⟨h0, sieve_nonzero_cond, fun a ha b hb => hmul a ha b hb⟩
  · rintro ⟨h0, sieve_nonzero_cond, hmul⟩
    refine ⟨q, ((h_jacobian_comp A g C q hg hC).1).mpr ⟨h0, sieve_nonzero_cond, fun j hj => ?_, hmul⟩, fun j => ?_⟩
    · rw [hq, seq_split_recurrence _ _ hg (by omega)]
    · rw [hq, recursive_coefficient_base_case_strict _ _ j.2, hw]
      simp [j.2]


private theorem ring_seminorm_finite_sum_le (ν : RingSeminorm A) (f : ℕ → A) (K : ℕ) :
    ν (∑ l ∈ Finset.range K, f l) ≤ ∑ l ∈ Finset.range K, ν (f l) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact (map_add_le_add ν _ _).trans (by linarith)

private theorem seminorm_product_minus_sum_bound (ν : RingSeminorm A) {x y : A} (c p : ℕ → A) {K s T : ℕ} (h_mul_le_19 : s ≤ T)
    (hx : ν x ≤ 2 ^ T) (hy : ν y ≤ 2 ^ T) (hc : ∀ l < K, ν (c l) ≤ 2 ^ s) (hp : ∀ l < K, ν (p l) ≤ 2 ^ T) :
    ν (x * y - ∑ l ∈ Finset.range K, c l * p l) ≤ 2 ^ (2 * T + K) := by
  have h_ramsey_bound : (2 : ℝ) ^ T * 2 ^ T = 2 ^ (2 * T) := by rw [← pow_add]; ring_nf
  have h1 : ν (x * y) ≤ 2 ^ (2 * T) :=
    (map_mul_le_mul ν x y).trans (h_ramsey_bound ▸ mul_le_mul hx hy (apply_nonneg _ _) (by positivity))
  have h2 : ∑ l ∈ Finset.range K, ν (c l * p l) ≤ ∑ _l ∈ Finset.range K, (2 : ℝ) ^ (2 * T) := by
    refine Finset.sum_le_sum fun l hl => (map_mul_le_mul ν _ _).trans ?_
    have hl' := Finset.mem_range.1 hl
    calc ν (c l) * ν (p l) ≤ 2 ^ s * 2 ^ T := mul_le_mul (hc l hl') (hp l hl') (apply_nonneg _ _) (by positivity)
      _ = 2 ^ (s + T) := by rw [pow_add]
      _ ≤ 2 ^ (2 * T) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  have hK : ((K + 1 : ℕ) : ℝ) ≤ 2 ^ K := by exact_mod_cast Nat.lt_two_pow_self
  push_cast at hK
  calc ν (x * y - ∑ l ∈ Finset.range K, c l * p l)
      ≤ ν (x * y) + ν (∑ l ∈ Finset.range K, c l * p l) := map_sub_le_add ν _ _
    _ ≤ 2 ^ (2 * T) + K * 2 ^ (2 * T) := add_le_add h1 ((ring_seminorm_finite_sum_le ν _ K).trans h2)
    _ = (K + 1) * 2 ^ (2 * T) := by ring
    _ ≤ 2 ^ K * 2 ^ (2 * T) := mul_le_mul_of_nonneg_right hK (by positivity)
    _ = 2 ^ (2 * T + K) := by rw [← pow_add, add_comm]

private theorem seq_seminorm_exponential_bound {g s : ℕ} (hg : 0 < g) (ν : RingSeminorm A) (F : ℕ → A⸨X⸩) (v : ℕ → A)
    (frame_derivative_formula : ∀ j < 4 * g + 2, ν (v j) ≤ 2)
    (hc : ∀ j ≤ 8 * g + 2, ∀ l : ℕ, ν ((F (2 * g) * F (j - 2 * g)).coeff (-(l : ℤ))) ≤ 2 ^ s) :
    ∀ n ≤ 8 * g + 2, ∀ j ≤ n, ν (hahn_series_recursive_coefficient g F v j) ≤ 2 ^ ((s + 2) * 4 ^ n) := by
  have hbase : ∀ n j, j < 4 * g + 2 → ν (hahn_series_recursive_coefficient g F v j) ≤ 2 ^ ((s + 2) * 4 ^ n) := by
    intro n j hj
    rw [recursive_coefficient_base_case_strict F v hj]
    refine (frame_derivative_formula j hj).trans ?_
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ((s + 2) * 4 ^ n) := pow_le_pow_right₀ (by norm_num) (Nat.one_le_iff_ne_zero.2 (by positivity))
  intro n
  induction n with
  | zero =>
    intro _ j hj
    exact hbase 0 j (by omega)
  | succ n ih =>
    intro hn j hj
    have ih' := ih (by omega)
    have hmono : (s + 2) * 4 ^ n ≤ (s + 2) * 4 ^ (n + 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    rcases Nat.lt_or_ge n j with hjn | hjn
    · have hj1 : j = n + 1 := by omega
      subst hj1
      rcases Nat.lt_or_ge (n + 1) (4 * g + 2) with hlt | hle
      · exact hbase _ _ hlt
      rw [seq_split_recurrence F v hg hle]
      have hA : s ≤ (s + 2) * 4 ^ n := le_trans (by omega) (Nat.le_mul_of_pos_right _ (by positivity))
      refine (seminorm_product_minus_sum_bound ν           _ _ hA (ih' _ (by omega)) (ih' _ (by omega))
        (fun l _ => hc (n + 1) hn l) (fun l hl => ih' l (by omega))).trans
        (pow_le_pow_right₀ (by norm_num) ?_)
      have h4 : n < 4 ^ n := Nat.lt_pow_self (by norm_num)
      rw [pow_succ]
      nlinarith
    · exact (ih' j hjn).trans (pow_le_pow_right₀ (by norm_num) hmono)

end Sequence

private theorem g_prime_lower_bound {g : ℕ} (hg : 0 < g) :
    2 * ((ex (ex (ex^[20 * (9 * g + 3)] g)) + 2) * 4 ^ (8 * g + 2)) + (8 * g + 3) ≤ ex (aux_def_g g) + 1 := by
  have hsq := iterate_ex_lower_bound g
  have h1 := linear_le_ex (ex^[20 * (9 * g + 3)] g)
  have h2 := linear_le_ex (ex (ex^[20 * (9 * g + 3)] g))
  unfold aux_def_g
  generalize ex^[20 * (9 * g + 3)] g = s0 at hsq h1 h2 ⊢
  generalize ex (ex s0) = x at h2 ⊢
  have hx : 16 * g + 8 ≤ x := by nlinarith
  have h4 : 4 ^ (8 * g + 2) ≤ 2 ^ x := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlt : x < 2 ^ x := Nat.lt_two_pow_self
  have hA : 2 * ((x + 2) * 4 ^ (8 * g + 2)) + (8 * g + 3) ≤ (x + 2) * 2 ^ (x + 2) := by
    have e : 2 ^ (x + 2) = 2 ^ x * 4 := by rw [pow_add]; norm_num
    rw [e]
    have h5 : (x + 2) * 4 ^ (8 * g + 2) ≤ (x + 2) * 2 ^ x := Nat.mul_le_mul_left _ h4
    have reduction_coordinate_height_dichotomy : x + 2 ≤ (x + 2) * 2 ^ x := Nat.le_mul_of_pos_right _ (by positivity)
    nlinarith
  have hB : (x + 2) * 2 ^ (x + 2) ≤ (8 * x + 2) ^ (8 * x + 2) :=
    calc (x + 2) * 2 ^ (x + 2) ≤ (8 * x + 2) * (8 * x + 2) ^ (x + 2) :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
      _ = (8 * x + 2) ^ (x + 3) := by ring
      _ ≤ (8 * x + 2) ^ (8 * x + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  unfold ex
  omega

private theorem count_scaled {g : ℕ} (hg : 0 < g) : 1 + (4 * g + 2) + (4 * g + 2) * (4 * g + 2) ≤ tower_exponential_bound_integral_covering_and_lifting g := by
  have h := product_le_target hg
  have h2 : (4 * g + 2) ^ 2 ≤ (4 * g + 2) ^ 2 * (2 * aux_def_g g + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  nlinarith

private theorem ring_hom_commutes_with_aeval_adic_valuation_main_theorems {σ S T : Type} [CommRing S] [CommRing T] (φ : S →+* T) (x : σ → S)
    (P : MvPolynomial σ ℤ) : φ (aeval x P) = aeval (φ ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C n => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hP]

theorem implication_a_d_to_h_holds : implication_a_d_to_h := by
  intro hE h_jacobian_comp g N S co hg hS hinj co_intertwining
  classical
  obtain ⟨R, _, t, C, ht, h_exists_18, hCS, hsurj, h_bound_58, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := hE.def_X g N S co hg hS co_intertwining
  set γ : Option (Fin N ⊕ Fin (4 * g + 2)) → MvPolynomial (Fin (4 * g + 2)) R :=
    fun o => o.elim (MvPolynomial.C t) (Sum.elim (fun p => MvPolynomial.C (C.pad_with_one co p)) X) with hγ
  have h_kernel_lattice : Function.Surjective (aeval γ : MvPolynomial _ ℤ → MvPolynomial (Fin (4 * g + 2)) R) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C r =>
      obtain ⟨Q, hQ⟩ := hsurj r
      refine ⟨rename (Option.map Sum.inl) Q, ?_⟩
      have hc : γ ∘ Option.map Sum.inl = (MvPolynomial.C ∘ fun o : Option (Fin N) => o.elim t (C.pad_with_one co)) := by
        funext o
        cases o <;> rfl
      rw [aeval_rename, ← hQ, ring_hom_commutes_with_aeval_adic_valuation_main_theorems MvPolynomial.C, hc]
      rfl
    | add P Q hP hQ =>
      obtain ⟨a, rfl⟩ := hP
      obtain ⟨b, rfl⟩ := hQ
      exact ⟨a + b, map_add _ _ _⟩
    | mul_X P j hP =>
      obtain ⟨a, rfl⟩ := hP
      exact ⟨a * X (some (Sum.inr j)), by simp [γ]⟩
  obtain ⟨ν, h_one_le_nu, norm_component, hlift⟩ := hE.norm.1 _ _ γ h_kernel_lattice
  have hF := homogeneous_poly_eval_bound_galois_valuation_analytic_structure _ MvPolynomial.C ν h_one_le_nu (norm_component none) (fun p => norm_component (some (Sum.inl p)))
  set F : ℕ → (MvPolynomial (Fin (4 * g + 2)) R)⸨X⸩ := fun j => (C.map MvPolynomial.C).f j with h_theta_zero_linear
  obtain ⟨-, hy, -, -, -⟩ := hE.build_step_result _ ν h_one_le_nu
  set s0 := ex^[20 * (9 * g + 3)] g with hs0
  have rational_in_zmultiples_implies_zero : ∀ j ≤ 8 * g + 2, bounded_by_m ν s0 (F j) := fun j hj =>
    (hy _ _ (hF j)).1 _ (iterate_ex_monotone_hahn_series_coefficients_and_embeddings_3 g (by omega))
  have hpc : ∀ i ≤ 8 * g + 2, ∀ j ≤ 8 * g + 2, ∀ l : ℕ, ν ((F i * F j).coeff (-(l : ℤ))) ≤ 2 ^ ex (ex s0) :=
    fun i hi j hj l => (hy _ _ ((hy _ _ ((hy _ _ (rational_in_zmultiples_implies_zero i hi)).2.2.2.2.1 _ (rational_in_zmultiples_implies_zero j hj))).1 _
      (linear_le_ex s0))).2.2.2.2.2 _ (by omega)
  set v₀ : ℕ → MvPolynomial (Fin (4 * g + 2)) R := fun j => if h : j < 4 * g + 2 then X ⟨j, h⟩ else 0 with hv₀
  set p := hahn_series_recursive_coefficient g F v₀ with hp
  have frame_derivative_formula : ∀ j < 4 * g + 2, ν (v₀ j) ≤ 2 := fun j hj => by
    rw [show v₀ j = γ (some (Sum.inr ⟨j, hj⟩)) by simp [v₀, hj, γ]]
    exact norm_component _
  set T := (ex (ex s0) + 2) * 4 ^ (8 * g + 2) with hT
  have hpT : ∀ j ≤ 8 * g + 2, ν (p j) ≤ 2 ^ T :=
    seq_seminorm_exponential_bound hg ν F v₀ frame_derivative_formula (fun j hj l => hpc _ (by omega) _ (by omega) l) _ le_rfl
  have h_mul_le_19 : ex (ex s0) ≤ T := by
    exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by positivity))
  have exp_nilpotent_intertiner := g_prime_lower_bound hg
  rw [← hs0] at exp_nilpotent_intertiner
  set σ := ex (aux_def_g g) + 1 with hσ
  have pow_two_bound : (2 : ℝ) ^ (2 * T + (8 * g + 3)) ≤ 2 ^ σ := pow_le_pow_right₀ (by norm_num) exp_nilpotent_intertiner
  have h_pow_bound_10 : (2 : ℝ) ^ T + 2 ^ T ≤ 2 ^ σ := by
    rw [← two_mul, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  set eqn : Unit ⊕ (Fin (4 * g + 2) ⊕ Fin (4 * g + 2) × Fin (4 * g + 2)) → MvPolynomial (Fin (4 * g + 2)) R :=
    Sum.elim (fun _ => p 0 - 1) (Sum.elim (fun j => if (j : ℕ) ∈ S then p j else 0)
      fun index_map_fin2_to_fin7 => p index_map_fin2_to_fin7.1 * p index_map_fin2_to_fin7.2 - ∑ l ∈ Finset.range (8 * g + 3), (F index_map_fin2_to_fin7.1 * F index_map_fin2_to_fin7.2).coeff (-(l : ℤ)) * p l) with h_separation_5
  have hbound : ∀ e, ν (eqn e) ≤ 2 ^ σ := by
    rintro (_ | j | ⟨a, b⟩)
    · refine (map_sub_le_add ν _ _).trans ?_
      have h1 : ν 1 ≤ 2 ^ T := h_one_le_nu.trans (one_le_pow₀ (by norm_num))
      exact (add_le_add (hpT 0 (by omega)) h1).trans h_pow_bound_10
    · simp only [eqn, Sum.elim_inr, Sum.elim_inl]
      split_ifs
      · exact (hpT _ (by omega)).trans ((le_add_of_nonneg_right (by positivity)).trans h_pow_bound_10)
      · rw [map_zero]; positivity
    · simp only [eqn, Sum.elim_inr]
      exact (seminorm_product_minus_sum_bound ν _ _ h_mul_le_19 (hpT _ (by omega)) (hpT _ (by omega))
        (fun l hl => hpc _ (by omega) _ (by omega) l) (fun l hl => hpT _ (by omega))).trans pow_two_bound
  have hQ : ∀ e, ∃ Q, bounded_height_number_field_structure (σ + 1) Q ∧ aeval γ Q = eqn e := fun e => hlift _ σ (hbound e)
  choose Q hQ using hQ
  have hP : ∀ e, ∃ P : MvPolynomial (Fin N ⊕ Fin (4 * g + 2)) ℤ, bounded_height_number_field_structure (tower_exponential_bound_integral_covering_and_lifting g) P ∧
      ∀ (L : Type) [CommRing L] (x : Fin N ⊕ Fin (4 * g + 2) → L) (t' : L), (small g : L) * t' = 1 →
        aeval x P = (small g : L) ^ (σ + 1) * aeval (fun o => o.elim t' x) (Q e) := by
    intro e
    obtain ⟨P, hP1, hP2⟩ := hE.norm.2 _ (small g) _ (Q e) (hQ e).1
    refine ⟨P, ⟨hP1.1.trans ?_, hP1.2.trans (Nat.pow_le_pow_right two_pos ?_)⟩, fun L _ x t' ht' => hP2 L x t' ht'⟩
    all_goals exact ex_aux_times_small_le_target hg
  choose P hPb hPe using hP
  have hcard : Fintype.card (Unit ⊕ (Fin (4 * g + 2) ⊕ Fin (4 * g + 2) × Fin (4 * g + 2))) ≤ tower_exponential_bound_integral_covering_and_lifting g := by
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
    have := count_scaled hg
    omega
  set eq := Fintype.equivFin (Unit ⊕ (Fin (4 * g + 2) ⊕ Fin (4 * g + 2) × Fin (4 * g + 2)))
  refine ⟨fun k => if h : k.1 < Fintype.card (Unit ⊕ (Fin (4 * g + 2) ⊕ Fin (4 * g + 2) × Fin (4 * g + 2)))
    then P (eq.symm ⟨k.1, h⟩) else 0, fun k => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact hPb _
    · exact ⟨by simp, by simp⟩
  intro L _ _ D v hD
  obtain ⟨h_ideal_restrict_eq, hDE, hDN, h_last_hyp_4⟩ := hD
  have hs : (small g : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  obtain ⟨ρ, rfl⟩ := h_bound_58 L D hs h_ideal_restrict_eq hDN h_last_hyp_4
  set ρ' : MvPolynomial (Fin (4 * g + 2)) R →+* L := MvPolynomial.eval₂Hom ρ v with h_one_le_rho
  have h_final_bound_4 : ρ t = (small g : L)⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    simpa using congrArg ρ ht
  have card_rho_bound : ρ' ∘ γ = fun o => o.elim (small g : L)⁻¹ (Sum.elim ((C.map ρ).pad_with_one co) v) := by
    funext o
    rcases o with _ | p | j
    · simp [γ, ρ', h_final_bound_4]
    · simp [γ, ρ', step_function_structure_matrix_step_filtration_foundations.pad_with_one, step_function_structure_matrix_step_filtration_foundations.c, step_function_structure_matrix_step_filtration_foundations.map, HahnSeries.map_coeff]
    · simp [γ, ρ']
  have v_le_bound_expr : ∀ e, aeval (Sum.elim ((C.map ρ).pad_with_one co) v) (P e) = 0 ↔ ρ' (eqn e) = 0 := by
    intro e
    rw [hPe e L _ _ (mul_inv_cancel₀ hs), ← card_rho_bound, ← ring_hom_commutes_with_aeval_adic_valuation_main_theorems]
    erw [(hQ e).2]
    rw [mul_eq_zero]
    simp [hs]
  set omega_element_up_component : ℕ → L := fun j => if h : j < 4 * g + 2 then v ⟨j, h⟩ else 0 with h_minimal_norm
  have h_norm_bound_4 : (fun i => (F i).map ρ') = (C.map ρ).f := by
    funext i
    ext n
    simp [F, ρ', step_function_structure_matrix_step_filtration_foundations.map, HahnSeries.map_coeff]
  have h_weight_cond : ρ' ∘ v₀ = omega_element_up_component := by
    funext j
    by_cases h : j < 4 * g + 2 <;> simp [v₀, omega_element_up_component, h, ρ']
  have hpL : ∀ j, ρ' (p j) = hahn_series_recursive_coefficient g (C.map ρ).f omega_element_up_component j := fun j => by
    rw [hp, seq_commutes_with_ring_hom, h_norm_bound_4, h_weight_cond]
  have supported_by_k : ∀ a b (n : ℤ), ρ' ((F a * F b).coeff n) = ((C.map ρ).f a * (C.map ρ).f b).coeff n := by
    intro a b n
    rw [← hahn_series_map_mul_coeff, ← congrFun h_norm_bound_4 a, ← congrFun h_norm_bound_4 b]
  have cubic_diophantine_bound_for_helper_fn : (∀ e, ρ' (eqn e) = 0) ↔ (hahn_series_recursive_coefficient g (C.map ρ).f omega_element_up_component 0 = 1 ∧
      (∀ j ∈ (C.map ρ).cardinality_delta_norm_bounds, hahn_series_recursive_coefficient g (C.map ρ).f omega_element_up_component j = 0) ∧ ∀ a ≤ 4 * g + 1, ∀ b ≤ 4 * g + 1,
        hahn_series_recursive_coefficient g (C.map ρ).f omega_element_up_component a * hahn_series_recursive_coefficient g (C.map ρ).f omega_element_up_component b =
          resolution_approximation_system.gen_element_of_index_schanuel_main_existence (hahn_series_recursive_coefficient g (C.map ρ).f omega_element_up_component) ((C.map ρ).f a * (C.map ρ).f b)) := by
    have e1 : ρ' (eqn (Sum.inl ())) = hahn_series_recursive_coefficient g (C.map ρ).f omega_element_up_component 0 - 1 := by simp [eqn, hpL]
    have e2 : ∀ j : Fin (4 * g + 2), ρ' (eqn (Sum.inr (Sum.inl j))) =
        if (j : ℕ) ∈ S then hahn_series_recursive_coefficient g (C.map ρ).f omega_element_up_component j else 0 := fun j => by
      simp only [eqn, Sum.elim_inr, Sum.elim_inl]
      split_ifs <;> simp [hpL]
    have eval_one_neg_three_sum_twelve : ∀ a b : Fin (4 * g + 2), ρ' (eqn (Sum.inr (Sum.inr (a, b)))) =
        hahn_series_recursive_coefficient g (C.map ρ).f omega_element_up_component a * hahn_series_recursive_coefficient g (C.map ρ).f omega_element_up_component b -
          resolution_approximation_system.gen_element_of_index_schanuel_main_existence (hahn_series_recursive_coefficient g (C.map ρ).f omega_element_up_component) ((C.map ρ).f a * (C.map ρ).f b) := fun a b => by
      rw [product_coefficient_expansion _ hDE (by omega) (by omega)]
      simp [eqn, hpL, supported_by_k, map_sum]
    have sieve_nonzero_cond : (C.map ρ).cardinality_delta_norm_bounds = S := h_last_hyp_4
    constructor
    · intro h
      refine ⟨sub_eq_zero.mp (e1 ▸ h _), fun j hj => ?_, fun a ha b hb => ?_⟩
      · have hj' : j < 4 * g + 2 := by have := (hS.2 j (sieve_nonzero_cond ▸ hj)).2; omega
        have h_mem_filter_10 : j ∈ S := sieve_nonzero_cond ▸ hj
        have := e2 ⟨j, hj'⟩
        rw [h] at this
        simp only [h_mem_filter_10, ↓reduceIte] at this
        exact this.symm
      · have := eval_one_neg_three_sum_twelve ⟨a, by omega⟩ ⟨b, by omega⟩
        rw [h] at this
        exact sub_eq_zero.mp this.symm
    · rintro ⟨h0, hgp, hab⟩ (_ | j | ⟨a, b⟩)
      · rw [e1, h0, sub_self]
      · rw [e2]
        split_ifs with hj
        · exact hgp _ (sieve_nonzero_cond ▸ hj)
        · rfl
      · rw [eval_one_neg_three_sum_twelve, hab _ (by omega) _ (by omega), sub_self]
  rw [← existence_equiv_coefficient_conditions h_jacobian_comp hg _ h_ideal_restrict_eq v] at cubic_diophantine_bound_for_helper_fn
  rw [← cubic_diophantine_bound_for_helper_fn]
  constructor
  · intro hk e
    have hi := (eq e).2
    have := hk ⟨_, hi.trans_le hcard⟩
    simp only [hi, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply] at this
    exact (v_le_bound_expr e).1 this
  · intro hk k
    dsimp only
    split_ifs with h
    · exact (v_le_bound_expr _).2 (hk _)
    · simp

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure
