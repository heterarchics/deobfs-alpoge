import Proofs.derivations_tau_algebraicity
import Proofs.derivation_pow_subgroup
import Proofs.valuation_power_span_bounds

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.weierstrass_approx_rank.V
open reduction_valuation_roth Submodule Set derivation_approximation_framework
open Fintype (card)
open derivation_approximation_framework.injective_reindex_bounded_degree (multidegree_induction matrix_det_one_option deg_lex_monomial_order mul_mem_pow_subgroup one_le_I1)
theorem aeval_valuation_one_preserved {S : Type} [CommSemiring S] (T v w : S) (q s a j r : ℕ) : (T ^ (q * s) * v ^ a) ^ j * (T ^ (q * r) * w) = T ^ (q * (s * j + r)) * (v ^ (a * j) * w) := by ring
theorem comm_semiring_power_product_identity_two {S : Type} [CommSemiring S] (M B K : S) (q s a j r : ℕ) : (M ^ a * B ^ (q * s)) ^ j * (K * B ^ (q * r)) = B ^ (q * (s * j + r)) * (M ^ (a * j) * K) := by ring
theorem nat_linear_inequality_division {d p s j r J a : ℕ} (hp : p = s * j + r) (l : (d + 2) * r ≤ p) (h : (d + 2) * s ≤ J * a) : (d + 1) * p ≤ J * (a * j) := by
  have := Nat.mul_le_mul_right j h
  subst hp
  nlinarith
theorem pair_finset (d e l : ℕ) : (d + 2) * ((e + l * (e + 1)) * (d + 2) + 1) ≤ (e + 1) * ((d + 2) ^ 2 * (l + 1)) := Nat.le.intro (k := (d + 2) * (d + 1)) (by ring)
variable {k Ω R L σ τ κ I Λ : Type} [Field k] [Field Ω] [Field R] [Field L] [Algebra Ω R] [Fintype κ] [DecidableEq κ] [Fintype τ] [Fintype σ] [DecidableEq σ]
theorem membership_valuation_iff {D : κ → Derivation Ω R R} {m : ℕ} {g : R} : g ∈ cubic_rational_function_identity D m ↔ ∀ O, derivation_on_ideal_derivation_extension_algebraic Ω O → cone_small_valuation D O m g 1 := pred_intersection_iff
theorem existence_filtered_submodule_chain {y : κ → R} {D : κ → Derivation Ω R R} (teichmuller_rep_eval : tangent_space_structure y D) {M e N : ℕ} {x : Fin M → R} {θ : R} (half_dim_intersection : noetherian_condition Ω y (D ·) x θ e N) (δ : τ → Derivation ℤ R R)
    (hδ : ∀ a c, δ a (algebraMap Ω R c) ∈ range (algebraMap Ω R)) {V : Submodule Ω R} (fg : V.FG) {m : ℕ} (m0 : 0 < m) (ρ w : ℕ) : ∃ (l : ℕ) (K : ℕ → Submodule Ω R),
      chain_of_boxes (δ ·) V K ρ ∧ ∀ i ≤ ρ, K i ≠ ⊥ ∧ (i * m + w) * (card κ + 1) ≤ m * l ∧ K i ≤ multiplicative_submultiplicative Ω (D ·) x θ (m * l) (i * m + w) := by
  have o : 1 ∈ span_of_images Ω x := subset_span (half_dim_intersection.mem (.inl rfl))
  have period_matrix_col0 : 1 ∈ derivation_approximation_framework.bounded_growth_witness Ω (D ·) x := by
    have : ∀ b : Option κ, ∃ i, x i = b.elim 1 y := fun b => half_dim_intersection.mem (by
      cases b
      exacts [.inl rfl, .inr ⟨_, rfl⟩])
    choose J left_kernel_of_one_minus_eps using this
    exact subset_span ⟨J, matrix_det_one_option (D ·) (x ∘ J) (left_kernel_of_one_minus_eps none) (fun a => (D a).map_one_eq_zero) fun a b => (congrArg (D a) (left_kernel_of_one_minus_eps (some b))).trans (teichmuller_rep_eval.dual a b)⟩
  obtain ⟨c, d, d0, d1, h⟩ := multidegree_induction x rfl o half_dim_intersection.top half_dim_intersection.ne δ hδ fg
  obtain ⟨l, hl⟩ : ∃ l, l = (ρ + w) * (card κ + 1) + 3 * c * ρ := ⟨_, rfl⟩
  have b : ∀ i ≤ ρ, c * (3 * (ρ - i)) + 3 * c * i + (i * m + w) * (card κ + 1) ≤ m * l := fun i hi => by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' m0
    rw [Nat.add_sub_cancel_left, hl]
    refine Nat.le.intro (k := ((m + 1) * t + m * w) * (card κ + 1) + m * (3 * c * (i + t))) ?_
    ring
  refine ⟨l, fun i => (span_of_images Ω x ^ (3 * c * i)).map (LinearMap.mulLeft Ω (θ ^ (m * l) * d ^ (3 * (ρ - i)))), ?_, fun i hi =>
    ⟨(Submodule.ne_bot_iff _).2 ⟨_, ⟨1, one_le_I1 o _, mul_one _⟩, mul_ne_zero (pow_ne_zero _ half_dim_intersection.ne) (pow_ne_zero _ d0)⟩, le_add_self.trans (b i hi), ?_⟩⟩
  · rintro i hi v fatou_component _ ⟨u, hu, rfl⟩
    have e1 : 3 * (ρ - i) = 3 * (ρ - (i + 1)) + 3 := by omega
    have := h (m * l) (3 * (ρ - (i + 1))) (3 * c * i) v fatou_component u hu
    rw [← e1, ← Nat.mul_succ] at this
    exact this
  · rintro _ ⟨u, hu, rfl⟩
    have := mul_mem_mul (mul_mem_mul (mem_span_singleton_self (R := Ω) (θ ^ (m * l))) (one_le_I1 period_matrix_col0 (i * m + w)))
      (deg_lex_monomial_order o (mul_mem_pow_subgroup (derivation_approximation_framework.injective_reindex_bounded_degree.pm d1 (3 * (ρ - i))) hu) (Nat.le_sub_of_add_le (b i hi)))
    rw [mul_one, ← mul_assoc] at this
    exact this
theorem additive_map_nonvanishing_product [DecidableEq τ] {p : ℕ} (C : R →+ R) (lin : ∀ a b, C (a ^ p * b) = a * C b) {t : τ → Ω} {z : κ → R}
    (gen : ∀ g : R, ∃ h : (τ ⊕ κ → Fin p) → R, g = ∑ α, h α ^ p * ∏ i, Sum.elim (algebraMap Ω R ∘ t) z i ^ (α i).1) {u η : R} (u0 : C u ≠ 0) (eta_pos : η ≠ 0) :
    ∃ (c : Ω) (α : κ → Fin p), C (c • (η * ∏ i, z i ^ (α i).1)) ≠ 0 := by
  by_contra! H
  obtain ⟨h, e⟩ := gen (u / η)
  refine u0 ?_
  rw [← div_mul_cancel₀ u eta_pos, e, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun α _ => ?_
  rw [mul_assoc, lin]
  refine mul_eq_zero_of_right _ (Eq.trans (congrArg C ?_) (H (∏ l, t l ^ (α (.inl l)).1) fun i => α (.inr i)))
  simp only [Fintype.prod_sum_type, Algebra.smul_def, map_prod, map_pow, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
  ring
omit [DecidableEq κ] in
theorem normalized_iterate_limit {p J b : ℕ} (C : R →+ R) (lin : ∀ a b, C (a ^ p * b) = a * C b) (z : Option κ → R) {U H F : Submodule Ω R} {ρ η : R}
    (hρ : span Ω (insert 1 (range z)) ^ J * span Ω {ρ} ≤ U) (hp : (card κ + 1) * p ≤ J * b) (hη : η ∈ H) (on : ∀ g ∈ U ^ b * H, C g ∈ F) (c : Ω) (α : κ → Fin p) :
    ∀ x ∈ insert 1 (range z), C (c • (ρ ^ b * η * ∏ i, z (some i) ^ (α i).1)) * x ∈ F := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = span Ω (insert 1 (range z)) := ⟨_, rfl⟩
  have s : ∀ x ∈ insert 1 (range z), x ∈ Y := fun x h => hY ▸ subset_span h
  rw [← hY] at hρ
  have o := s 1 (.inl rfl)
  have extended_model : ∀ S : Finset κ, ∏ i ∈ S, z (some i) ^ (α i).1 ∈ Y ^ (S.card * p) := fun S => by
    induction S using Finset.cons_induction with
    | empty => exact one_le_I1 o _
    | cons i S hi ih =>
      rw [Finset.prod_cons, Finset.card_cons, Nat.succ_mul, add_comm]
      exact mul_mem_pow_subgroup (deg_lex_monomial_order o (pow_mem_pow Y (s _ (.inr ⟨some i, rfl⟩)) _) (α i).2.le) ih
  intro x hx
  have a := deg_lex_monomial_order o (mul_mem_pow_subgroup (extended_model Finset.univ) (pow_mem_pow Y (s x hx) p)) (j := J * b) (by rwa [Finset.card_univ, ← Nat.succ_mul])
  have e := Submodule.mul_mem_mul a (pow_mem_pow _ (mem_span_singleton_self (R := Ω) ρ) b)
  rw [pow_mul, ← mul_pow] at e
  have d := on _ (smul_mem _ c (Submodule.mul_mem_mul (pow_le_pow_left' hρ b e) hη))
  rw [mul_comm, ← lin]
  convert d using 2
  rw [mul_smul_comm]
  congr 1
  ring
theorem span_product_decomposition_weierstrass_approximation_rank_bound [Algebra Ω L] [Fintype I] (ι : I → R →ₐ[Ω] L) (r : Λ → R) (r' : (I → Λ) → L) {G : Set Λ} (h : ∀ g : I → Λ, (∀ i, g i ∈ G) → r' g = ∏ i, ι i (r (g i))) :
    span Ω {a | ∃ g : I → Λ, (∀ i, g i ∈ G) ∧ a = r' g} = ∏ i, (span Ω (r '' G)).map (ι i).toLinearMap := by
  refine Eq.trans ?_ (valuation_derivation_bounds_2.main_existence_and_tower_bounds.product_span_equals_product_of_spans (k := Ω) ι _)
  rw [span_eq, valuation_derivation_bounds_2.main_existence_and_tower_bounds.conditional_select]
  congr 1
  ext a
  refine ⟨fun ⟨g, q, e⟩ => ⟨fun i => r (g i), fun i => ⟨_, q i, rfl⟩, (e.trans (h g q)).symm⟩, fun ⟨f, q, e⟩ => ?_⟩
  choose g a1 a2 using q
  exact ⟨g, a1, e.symm.trans ((Finset.prod_congr rfl fun i _ => congrArg (ι i) (a2 i).symm).trans (h g a1).symm)⟩
variable [Algebra k L] {D : σ → Derivation k L L} {O : ValuationSubring L}
theorem cons_bit {m m' : ℕ} {g : L} {γ γ' : O.ValueGroup} (a : cone_small_valuation D O m g γ) (e : m = m') (l : γ ≤ γ') : cone_small_valuation D O m' g γ' := e ▸ a.mono l
theorem valuation_span_power_bound_weierstrass_approximation_rank_bound [Algebra Ω L] (t : τ → Ω) (o' : Over k O) (o : Over Ω O) (e a : ℕ) {S : Set L} {m : ℕ} (h : ∀ x ∈ S, cone_small_valuation D O m x 1) :
    ∀ x ∈ span k (insert 1 (range (algebraMap Ω L ∘ t))) ^ e * span k S ^ a, cone_small_valuation D O (m * a) x 1 := fun x hx =>
  valuation_derivation_bounds_2.main_existence_and_tower_bounds.eval_mul_transfer t o' o e (S := (span k S ^ a : Submodule k L)) (fun _ q => cons_bit (pred_submodule_pow (o := o') (span_le.2 h) a q) (mul_comm _ _) (one_pow _).le) x (by rwa [span_eq])
omit [Fintype τ] in
theorem binomial_poly_def [Fintype Λ] (o : Over k O) {t : τ → L} {b : Λ → L} (hb : range t ⊆ range b) {M 𝒦 B : Submodule k L} (hB : B = span k (insert 1 (range t))) {s r a q c : ℕ} (s0 : 0 < s)
    (rescaled_y_flow : M ≤ pred_submodule D s (ht b O ^ ((q + 1) * s)) k o) (k_le_pred_submodule : 𝒦 ≤ pred_submodule D ((r + 1) * a + 1) (ht b O ^ c) k o) {g : L}
    (val : ∀ β ≠ (0 : L), (∃ γ < O.valuation β ^ s, ∀ g ∈ M ^ a * B ^ (q * s), cone_small_valuation D O (s * a) g γ) ∨ ((∀ g ∈ M ^ a * B ^ (q * s), cone_small_valuation D O (s * a) g (O.valuation β ^ s)) ∧
      ∀ η ∈ 𝒦 * B ^ (q * r), cone_small_valuation D O ((r + 1) * a + 1) η (O.valuation β ^ (r + 1))) → cone_small_valuation D O (a + 1) g (O.valuation β)) : cone_small_valuation D O (a + 1) g (ht b O ^ ((q + 1) * (a + 1))) := by
  obtain ⟨β, -, h_beta_3, hβ⟩ := height_attained b O
  have h1 := height_one_le_derivation_approximation_framework b O
  have mem_bot_filter : B ≤ pred_submodule D 0 (ht b O) k o := hB.le.trans (span_le.2 (by
    rintro _ (rfl | q)
    · exact pred_zero_iff.2 ((map_one _).trans_le h1)
    · obtain ⟨x, rfl⟩ := hb q
      exact pred_zero_iff.2 (valuation_le_height b O x)))
  have aG := pred_submodule_mul (pred_submodule_pow rescaled_y_flow a) (pred_submodule_pow mem_bot_filter (q * s))
  have aH := pred_submodule_mul k_le_pred_submodule (pred_submodule_pow mem_bot_filter (q * r))
  generalize ht b O = h at aG aH h1 hβ ⊢
  have fatou_component : O.valuation (β ^ ((q + 1) * (a + 1))) = h ^ ((q + 1) * (a + 1)) := by rw [map_pow, hβ]
  refine cons_bit (val _ (pow_ne_zero _ h_beta_3) ?_) rfl fatou_component.le
  rw [fatou_component]
  rcases h1.eq_or_lt with rfl | u
  · exact .inr ⟨fun g x => cons_bit (aG x) (by ring) (by simp), fun g x => cons_bit (aH x) (by ring) (by simp)⟩
  · refine .inl ⟨_, ?_, fun g x => cons_bit (aG x) (by ring) le_rfl⟩
    rw [← pow_mul, ← pow_mul, ← pow_add]
    exact pow_lt_pow_right₀ u (by nlinarith)
end transcendence_main_conjectures.weierstrass_approx_rank.V
