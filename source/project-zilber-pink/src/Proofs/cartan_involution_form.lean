import Proofs.ad_eigenspace_filtration

set_option autoImplicit false

noncomputable section
namespace almost_complex_lattice_automorphic.N.A
open Module Submodule
variable {G : Type} [LieRing G] [LieAlgebra ℝ G]

structure cartan_involution_structure (κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (θ : G →ₗ[ℝ] G) : Prop where
  tr : ∀ x y, κ x y = LinearMap.trace ℝ G (ad x * ad y)
  sq : ∀ x, θ (θ x) = x
  lie : ∀ x y, θ ⁅x, y⁆ = ⁅θ x, θ y⁆
  iso : ∀ x y, κ (θ x) y = κ x (θ y)
  pos : ∀ x, x ≠ 0 → κ x (θ x) < 0
def quasi_parallelogram_law (κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (θ : G →ₗ[ℝ] G) : G →ₗ[ℝ] G →ₗ[ℝ] ℝ := -κ.compl₂ θ

namespace cartan_involution_structure
variable {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ} {θ : G →ₗ[ℝ] G}
theorem twisted_bilinear_form_eval (x y : G) : quasi_parallelogram_law κ θ x y = -κ x (θ y) := rfl
variable (C : cartan_involution_structure κ θ)
include C
theorem symm (x y : G) : κ x y = κ y x := by rw [C.tr, C.tr, LinearMap.trace_mul_comm]
theorem action_preserves_membership (a x y : G) : κ ⁅a, x⁆ y = -κ x ⁅a, y⁆ := by
  rw [C.tr, C.tr]
  exact LieModule.traceForm_apply_lie_apply' ℝ G G a x y
theorem twisted_form_symmetric (x y : G) : quasi_parallelogram_law κ θ x y = quasi_parallelogram_law κ θ y x := by rw [twisted_bilinear_form_eval, twisted_bilinear_form_eval, C.symm, C.iso]
theorem twisted_form_theta_invariant (x y : G) : quasi_parallelogram_law κ θ (θ x) (θ y) = quasi_parallelogram_law κ θ x y := by rw [twisted_bilinear_form_eval, twisted_bilinear_form_eval, C.iso, C.sq]
theorem twisted_form_bracket_identity (a x y : G) : quasi_parallelogram_law κ θ ⁅a, x⁆ y = -quasi_parallelogram_law κ θ x ⁅θ a, y⁆ := by rw [twisted_bilinear_form_eval, twisted_bilinear_form_eval, C.action_preserves_membership, C.lie, C.sq]
theorem p_inv_positive {x : G} (h : x ≠ 0) : 0 < quasi_parallelogram_law κ θ x x := neg_pos.2 (C.pos x h)
theorem twisted_form_nonneg (x : G) : 0 ≤ quasi_parallelogram_law κ θ x x := (eq_or_ne x 0).elim (fun e => by simp [e]) fun h => (C.p_inv_positive h).le
theorem q_vanishes_beyond_n {x : G} (h : quasi_parallelogram_law κ θ x x = 0) : x = 0 := by_contra fun n => (C.p_inv_positive n).ne' h
theorem cons_bit (x y : G) : quasi_parallelogram_law κ θ x y ^ 2 ≤ quasi_parallelogram_law κ θ x x * quasi_parallelogram_law κ θ y y := by
  have := discrim_le_zero (a := quasi_parallelogram_law κ θ x x) (b := 2 * quasi_parallelogram_law κ θ x y) (c := quasi_parallelogram_law κ θ y y) fun t => by
    have := C.twisted_form_nonneg (t • x + y)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, C.twisted_form_symmetric y x] at this
    linarith
  rw [discrim] at this
  linarith
theorem bracket_theta_eigenvalue_negation {h x : G} {c : ℝ} (p : θ h = -h) (e : ⁅h, x⁆ = c • x) : ⁅h, θ x⁆ = -c • θ x := by
  have := congrArg θ e
  rw [C.lie, p, neg_lie, map_smul] at this
  rw [neg_smul, ← this, neg_neg]
theorem multidim_character_sum {h x y : G} {a b : ℝ} (p : θ h = -h) (hx : ⁅h, x⁆ = a • x) (hy : ⁅h, y⁆ = b • y) (n : a ≠ b) :
    quasi_parallelogram_law κ θ x y = 0 := by
  have := C.twisted_form_bracket_identity h x y
  simp only [p, hx, hy, neg_lie, map_neg, map_smul, LinearMap.smul_apply, smul_eq_mul, neg_neg] at this
  exact (mul_eq_mul_right_iff.1 this).resolve_left n
theorem twisted_form_nested_bracket_nonneg {e u : G} (h : ⁅e, u⁆ = 0) : 0 ≤ quasi_parallelogram_law κ θ ⁅(-4 : ℝ) • ⁅e, θ e⁆, u⁆ u := by
  rw [smul_lie, lie_lie, h, lie_zero, sub_zero, map_smul, LinearMap.smul_apply, C.twisted_form_bracket_identity, smul_eq_mul]
  linarith [C.twisted_form_nonneg ⁅θ e, u⁆]

@[reducible] def index_type_constructor : InnerProductSpace.Core ℝ G where
  inner x y := quasi_parallelogram_law κ θ x y
  conj_inner_symm x y := C.twisted_form_symmetric y x
  re_inner_nonneg := C.twisted_form_nonneg
  add_left x y z := by simp
  smul_left x y r := by simp
  definite _ := C.q_vanishes_beyond_n

variable [FiniteDimensional ℝ G]
theorem ad_double_root_element {h : G} (p : θ h = -h) : diagonalizable_ad h := by
  letI := C.index_type_constructor.toNormedAddCommGroup
  letI : InnerProductSpace ℝ G := InnerProductSpace.ofCore C.index_type_constructor.toCore
  exact orthogonal_eq_bot_iff.1 (LinearMap.IsSymmetric.orthogonalComplement_iSup_eigenspaces_eq_bot (T := ad h)
    fun x y => (C.twisted_form_bracket_identity h x y).trans (by rw [p, neg_lie, map_neg, neg_neg]; rfl))

theorem proj (S : Submodule ℝ G) (x : G) : ∃ r ∈ S, ∀ u ∈ S, quasi_parallelogram_law κ θ u (x - r) = 0 := by
  letI := C.index_type_constructor.toNormedAddCommGroup
  letI : InnerProductSpace ℝ G := InnerProductSpace.ofCore C.index_type_constructor.toCore
  obtain ⟨r, a, z, b, rfl⟩ := S.exists_add_mem_mem_orthogonal x
  exact ⟨r, a, fun u h => by rw [add_sub_cancel_left]; exact b u h⟩

theorem has_transition (x y : G) : quasi_parallelogram_law κ θ ⁅x, y⁆ ⁅x, y⁆ ≤ quasi_parallelogram_law κ θ x x * quasi_parallelogram_law κ θ y y := by
  letI := C.index_type_constructor.toNormedAddCommGroup
  letI : InnerProductSpace ℝ G := InnerProductSpace.ofCore C.index_type_constructor.toCore
  let b := stdOrthonormalBasis ℝ G
  have e : quasi_parallelogram_law κ θ x x = ∑ i, inner ℝ ⁅θ x, b i⁆ ⁅θ x, b i⁆ := by
    rw [twisted_bilinear_form_eval, C.tr, LinearMap.trace_eq_sum_inner _ b, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => neg_eq_iff_eq_neg.2 ((C.twisted_form_symmetric _ _).trans (C.twisted_form_bracket_identity _ _ _))
  rw [e, Finset.sum_mul]
  refine (b.sum_inner_mul_inner ⁅x, y⁆ ⁅x, y⁆).ge.trans (Finset.sum_le_sum fun i _ => ?_)
  have := C.cons_bit y ⁅θ x, b i⁆
  show quasi_parallelogram_law κ θ _ _ * quasi_parallelogram_law κ θ _ _ ≤ quasi_parallelogram_law κ θ _ _ * _
  rw [C.twisted_form_symmetric (b i), C.twisted_form_bracket_identity]
  linarith
end cartan_involution_structure

theorem loc_nonvanishing_eventually [FiniteDimensional ℝ G] {h : G} {S P : Submodule ℝ G} (d : diagonalizable_ad h) (s : ad_invariant_submodule_filtration_weight_decomposition h S)
    (H : ∀ (c : ℝ), ∀ x ∈ S, x ≠ 0 → ⁅h, x⁆ = c • x → x ∈ P) : S ≤ P := coefficients_small_mod_p d s fun c x a b => by
  by_cases n : x = 0
  exacts [n ▸ P.zero_mem, H c x a n b]

theorem scaled_cardinality {w a b c : G} (ha : ⁅w, a⁆ = (2 : ℝ) • a) (hb : ⁅w, b⁆ = (-2 : ℝ) • b) (hc : ⁅w, c⁆ = 0)
    (h : a + b + c = 0) : a = 0 ∧ c = 0 := by
  have h1 := congrArg (⁅w, ·⁆) h
  have h2 := congrArg (⁅w, ·⁆) h1
  simp only [lie_add, ha, hb, hc, lie_zero, lie_smul] at h1 h2
  exact ⟨by linear_combination (norm := module) (1 / 4 : ℝ) • h1 + (1 / 8 : ℝ) • h2,
    by linear_combination (norm := module) h - (1 / 4 : ℝ) • h2⟩

structure Or (θ : G →ₗ[ℝ] G) (y : G) {r : ℕ} (e : Fin r → G) : Prop where
  exp_decay_factor : ∀ i j, ⁅e i, e j⁆ = 0
  eval_shifted : ∀ i j, i ≠ j → ⁅e i, θ (e j)⁆ = 0
  def_complement_element : ∀ i, ⁅y - ∑ j, (e j + θ (e j)), e i⁆ = 0
  he : ∀ i, ⁅h_lift_zmod e (θ ∘ e) i, e i⁆ = (2 : ℝ) • e i
structure complex_structure_data (κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (θ : G →ₗ[ℝ] G) (y : G) (p : ∀ r, (Fin r → G) → Prop) : Prop extends cartan_involution_structure κ θ where
  fix : θ y = y
  exists_commute : ∀ v, θ v = v → ⁅y, v⁆ = 0
  spec : ∀ H, θ H = -H → ∃ (r : ℕ) (e : Fin r → G) (l : Fin r → ℝ), StrictAnti l ∧ (∀ i, 0 < l i ∧ e i ≠ 0) ∧ p r e ∧
    Or θ y e ∧ H = period_domain_seminorm_axiom_bundle.has_transition e (θ ∘ e) l
structure principal_element_conditions (θ : G →ₗ[ℝ] G) (y E w : G) : Prop where
  eq : w = (-4 : ℝ) • ⁅E, θ E⁆
  top : ⁅w, E⁆ = (2 : ℝ) • E
  mid : ⁅w, y - (E + θ E)⁆ = 0
  tower_one_lower_bound : ∀ (c : ℝ) (x : G), 2 < |c| → ⁅w, x⁆ = c • x → x = 0

section
variable {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ} {θ : G →ₗ[ℝ] G} {y E w N : G} {p : ∀ r, (Fin r → G) → Prop} {r : ℕ} {e : Fin r → G}

theorem Or.weight_at_j_nonzero (O : Or θ y e) (i j : Fin r) : ⁅h_lift_zmod e (θ ∘ e) i, e j⁆ = (if i = j then (2 : ℝ) else 0) • e j := by
  split_ifs with n
  · exact n ▸ O.he i
  · rw [zero_smul]
    exact coroot_orthogonal_to_commuting (O.exp_decay_factor i j) (by rw [← lie_skew, Function.comp_apply, O.eval_shifted j i (Ne.symm n), neg_zero])
theorem Or.orthogonal_bracket_yields_scalar (O : Or θ y e) (l : Fin r → ℝ) (j : Fin r) : ⁅period_domain_seminorm_axiom_bundle.has_transition e (θ ∘ e) l, e j⁆ = (2 * l j) • e j := by
  simpa [mul_comm] using period_domain_seminorm_axiom_bundle.bracket_linear_combination_eigenvalue_coroot_bracket_relations (fun i => O.weight_at_j_nonzero i j) l
theorem Or.row_update_pair (O : Or θ y e) (s : Finset (Fin r)) (a b : Fin r → ℝ) :
    (-4 : ℝ) • ⁅∑ i ∈ s, a i • e i, θ (∑ i ∈ s, b i • e i)⁆ = ∑ i ∈ s, (a i * b i) • h_lift_zmod e (θ ∘ e) i := by
  rw [sum_lie, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_sum, lie_sum, Finset.sum_eq_single_of_mem i hi fun j _ n => by simp [O.eval_shifted i j n.symm]]
  simp only [map_smul, smul_lie, lie_smul, h_lift_zmod, Function.comp_apply]
  module
theorem Or.h_nonzero (P : complex_structure_data κ θ y p) (O : Or θ y e) (i : Fin r) : ⁅h_lift_zmod e (θ ∘ e) i, y - ∑ j, (e j + θ (e j))⁆ = 0 := by
  have := congrArg θ (O.def_complement_element i)
  simp only [P.lie, map_sub, map_sum, map_add, P.fix, P.sq, map_zero, add_comm (θ _)] at this
  exact coroot_orthogonal_to_commuting (by rw [← lie_skew, O.def_complement_element, neg_zero]) (by rw [← lie_skew, Function.comp_apply, this, neg_zero])

def bracket_scaled (y N : G) : G := (2 : ℝ) • ⁅N, y⁆
def eigenvalue_bound_set (κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (θ : G →ₗ[ℝ] G) (y w : G) (c : ℝ) : Set G :=
  {N | N ∈ ev w 2 ∧ ∀ u ∈ ev w 2, c * quasi_parallelogram_law κ θ u u ≤ quasi_parallelogram_law κ θ ⁅bracket_scaled y N, u⁆ u}
def flat_up_to_order (U : Submodule ℝ G) : Set G := {N | ∀ u ∈ U, ∃ v, u = ⁅N, ⁅N, v⁆⁆}

theorem principal_element_conditions.ad_orthogonality (T : principal_element_conditions θ y E w) {u v : G} (a : u ∈ ev w 2) (b : v ∈ ev w 2) : ⁅u, v⁆ = 0 :=
  T.tower_one_lower_bound _ _ (by norm_num) (bracket_eigenvalue_sum (J_mem_ev_J.1 a) (J_mem_ev_J.1 b))

variable (P : complex_structure_data κ θ y p) (T : principal_element_conditions θ y E w)
include P T
theorem principal_element_conditions.neg_2 : θ w = -w := by rw [T.eq, map_smul, P.lie, P.sq, ← lie_skew, smul_neg]

theorem principal_element_conditions.p_adic_prime_nonzero (h : N ∈ ev w 2) : ⁅N, y - (E + θ E)⁆ = 0 ∧ ⁅N, y⁆ = ⁅N, θ E⁆ := by
  have n := T.neg_2 P
  have a := P.exists_commute (N + θ N) (by rw [map_add, P.sq, add_comm])
  have b := T.ad_orthogonality (J_mem_ev_J.2 T.top) h
  have b' := congrArg θ b
  rw [P.lie, map_zero] at b'
  have m := T.mid.trans (zero_smul ℝ (y - (E + θ E))).symm
  have k := (scaled_cardinality (w := w) (a := ⁅y - (E + θ E), N⁆) (b := ⁅y - (E + θ E), θ N⁆) (c := ⁅E, θ N⁆ + ⁅θ E, N⁆)
    (by simpa only [zero_add] using bracket_eigenvalue_sum m (J_mem_ev_J.1 h))
    (by simpa only [zero_add] using bracket_eigenvalue_sum m (P.bracket_theta_eigenvalue_negation n (J_mem_ev_J.1 h)))
    (by rw [lie_add, bracket_eigenvalue_sum T.top (P.bracket_theta_eigenvalue_negation n (J_mem_ev_J.1 h)), bracket_eigenvalue_sum (P.bracket_theta_eigenvalue_negation n T.top) (J_mem_ev_J.1 h)]; simp) (by
      simp only [sub_lie, add_lie, lie_add, b, b'] at a ⊢
      linear_combination (norm := module) a)).1
  rw [← lie_skew, neg_eq_zero] at k
  refine ⟨k, ?_⟩
  rwa [lie_sub, lie_add, T.ad_orthogonality h (J_mem_ev_J.2 T.top), zero_add, sub_eq_zero] at k

theorem principal_element_conditions.height_one_inv_le_two (h : N ∈ ev w 2) : θ (bracket_scaled y N) = -bracket_scaled y N ∧ ⁅bracket_scaled y N, E⁆ = -N ∧ ⁅bracket_scaled y N, y - (E + θ E)⁆ = 0 ∧
    ⁅w, bracket_scaled y N⁆ = 0 := by
  obtain ⟨a, b⟩ := T.p_adic_prime_nonzero P h
  have c := congrArg θ (T.p_adic_prime_nonzero P (J_mem_ev_J.2 T.top)).1
  rw [P.lie, map_sub, map_add, P.fix, P.sq, add_comm, map_zero] at c
  have d := P.exists_commute (N + θ N) (by rw [map_add, P.sq, add_comm])
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← lie_skew, neg_eq_zero, add_lie] at d
    rw [bracket_scaled, map_smul, P.lie, P.fix, eq_neg_of_add_eq_zero_right d, smul_neg]
  · have := J_mem_ev_J.1 h
    rw [T.eq, smul_lie, ← lie_skew, ← lie_skew E, lie_neg] at this
    rw [bracket_scaled, b, smul_lie, lie_lie, T.ad_orthogonality h (J_mem_ev_J.2 T.top), lie_zero]
    linear_combination (norm := module) (-1 / 2 : ℝ) • this
  · rw [bracket_scaled, b, smul_lie, lie_lie, a, c]
    simp
  · rw [bracket_scaled, b, lie_smul, bracket_eigenvalue_sum (J_mem_ev_J.1 h) (P.bracket_theta_eigenvalue_negation (T.neg_2 P) T.top)]
    simp

theorem principal_element_conditions.lift_mul_invariance : (-2 : ℝ) • E ∈ eigenvalue_bound_set κ θ y w 2 := ⟨smul_mem _ _ (J_mem_ev_J.2 T.top), fun u hu => by
  have : bracket_scaled y ((-2 : ℝ) • E) = w := by
    rw [bracket_scaled, smul_lie, (T.p_adic_prime_nonzero P (J_mem_ev_J.2 T.top)).2, T.eq]
    module
  rw [this]
  simp [J_mem_ev_J.1 hu]⟩

variable [FiniteDimensional ℝ G]
theorem principal_element_conditions.split {c : ℝ} (c0 : 0 ≤ c) (h : N ∈ eigenvalue_bound_set κ θ y w c) : ∃ (r : ℕ) (e : Fin r → G) (t : Fin r → ℝ), p r e ∧ Or θ y e ∧
    (∀ k, c ≤ 2 * (t k - 1) ∧ e k ≠ 0 ∧ e k ∈ ev w 2) ∧ E = ∑ k, e k ∧ N = ∑ k, (-2 * (t k - 1)) • e k ∧
    w = ∑ k, h_lift_zmod e (θ ∘ e) k ∧ bracket_scaled y N = ∑ k, (t k - 1) • h_lift_zmod e (θ ∘ e) k ∧
    quasi_parallelogram_law κ θ (∑ k, (t k)⁻¹ • e k) (∑ k, (t k)⁻¹ • e k) ≤ quasi_parallelogram_law κ θ E E := by
  obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := T.height_one_inv_le_two P h.1
  have n : θ (w + bracket_scaled y N) = -(w + bracket_scaled y N) := by rw [map_add, T.neg_2 P, a1, neg_add]
  obtain ⟨r, e, t, -, t0, perm_cond_apply, O, hH⟩ := P.spec _ n
  have lo : ∀ u ∈ ev w 2, (2 + c) * quasi_parallelogram_law κ θ u u ≤ quasi_parallelogram_law κ θ ⁅w + bracket_scaled y N, u⁆ u := fun u hu => by
    simpa [J_mem_ev_J.1 hu, add_mul] using h.2 u hu
  have lo' : ∀ u ∈ ev w 2, u ≠ 0 → ∀ s : ℝ, ⁅w + bracket_scaled y N, u⁆ = s • u → 2 + c ≤ s := fun u hu u0 s b =>
    le_of_mul_le_mul_right (by simpa [b, -add_lie] using lo u hu) (P.p_inv_positive u0)
  have eval_poly_mv_at : ∀ k, ⁅w + bracket_scaled y N, e k⁆ = (2 * t k) • e k := fun k => hH ▸ O.orthogonal_bracket_yields_scalar t k
  have e1 : E = ∑ k, e k := by
    let S := ⨆ s : {s : ℝ // 0 < s}, ev (w + bracket_scaled y N) s
    have d1 : E - ∑ k, e k ∈ S := sub_mem (loc_nonvanishing_eventually (S := ev w 2) (P := S) (P.ad_double_root_element n)
      (eigenspace_invariant_if_commute (by rw [lie_add, lie_self, a_le_t_minus_invR_times_J_with_Q, add_zero]) 2) (fun s x a x0 b => mem_iSup_of_mem
        ⟨s, by linarith [lo' x a x0 s b]⟩ (J_mem_ev_J.2 b)) (J_mem_ev_J.2 T.top))
      (sum_mem fun k _ => mem_iSup_of_mem ⟨2 * t k, by linarith [(t0 k).1]⟩ (J_mem_ev_J.2 (eval_poly_mv_at k)))
    have one_le_I_one : ∀ (x : G) (s : ℝ), s ≤ 0 → ⁅w + bracket_scaled y N, x⁆ = s • x → S ≤ LinearMap.ker (quasi_parallelogram_law κ θ x) := fun x s a b =>
      iSup_le fun s' z hz => P.multidim_character_sum n b (J_mem_ev_J.1 hz) (a.trans_lt s'.2).ne
    have one_le_two_pow_nat : S ≤ LinearMap.ker ((quasi_parallelogram_law κ θ (E - ∑ k, e k)).comp θ) := iSup_le fun s z hz =>
      (P.twisted_form_symmetric _ _).trans (one_le_I_one _ _ (neg_nonpos.2 s.2.le) (P.bracket_theta_eigenvalue_negation n (J_mem_ev_J.1 hz)) d1)
    have positive_definite_preserved_by : quasi_parallelogram_law κ θ _ _ = 0 := one_le_I_one ((y - ∑ j, (e j + θ (e j))) - (y - (E + θ E))) 0 le_rfl (by
      rw [lie_sub, add_lie _ _ (y - (E + θ E)), T.mid, a3, hH, period_domain_seminorm_axiom_bundle.bracket_linear_combination_eigenvalue_coroot_bracket_relations (m := 0) (by simpa [-lie_sub] using O.h_nonzero P)]
      simp) d1
    have k_times_Co_le : quasi_parallelogram_law κ θ _ (θ _) = 0 := one_le_two_pow_nat d1
    rw [show y - ∑ j, (e j + θ (e j)) - (y - (E + θ E)) = (E - ∑ k, e k) + θ (E - ∑ k, e k) by
      rw [Finset.sum_add_distrib, map_sub, map_sum]; abel, map_add, LinearMap.add_apply, P.twisted_form_symmetric (θ _), k_times_Co_le,
      add_zero] at positive_definite_preserved_by
    exact sub_eq_zero.1 (P.q_vanishes_beyond_n positive_definite_preserved_by)
  have e2 : w = ∑ k, h_lift_zmod e (θ ∘ e) k := by simpa [-map_sum, ← e1, T.eq] using O.row_update_pair Finset.univ 1 1
  have g_inverse_lipschitz : ∀ k, e k ∈ ev w 2 := fun k => J_mem_ev_J.2 (by simpa [e2, period_domain_seminorm_axiom_bundle.has_transition] using O.orthogonal_bracket_yields_scalar 1 k)
  have eventually_property_c_at_top : ∀ a : Fin r → ℝ, ⁅w + bracket_scaled y N, ∑ k, a k • e k⁆ = ∑ k, (a k * (2 * t k)) • e k := fun a => by
    simp only [lie_sum, lie_smul, eval_poly_mv_at, smul_smul]
  refine ⟨r, e, t, perm_cond_apply, O, fun k => ⟨by linarith [lo' _ (g_inverse_lipschitz k) (t0 k).2 _ (eval_poly_mv_at k)], (t0 k).2, g_inverse_lipschitz k⟩, e1, ?_, e2, ?_, ?_⟩
  · have := eventually_property_c_at_top 1
    simp only [Pi.one_apply, one_smul, one_mul, ← e1, add_lie, T.top, a2] at this
    simp only [mul_sub, sub_smul, Finset.sum_sub_distrib, neg_mul, neg_smul, Finset.sum_neg_distrib, ← this, mul_one,
      ← Finset.smul_sum, ← e1]
    module
  · simp only [sub_smul, Finset.sum_sub_distrib, one_smul, ← e2]
    exact eq_sub_of_add_eq' hH
  · have k := lo (∑ k, (t k)⁻¹ • e k) (sum_mem fun k _ => smul_mem _ _ (g_inverse_lipschitz k))
    rw [eventually_property_c_at_top] at k
    simp only [mul_left_comm _ (2 : ℝ), fun k => inv_mul_cancel₀ (t0 k).1.ne', mul_one] at k
    rw [← Finset.smul_sum, ← e1, map_smul, LinearMap.smul_apply, smul_eq_mul] at k
    generalize ∑ k, (t k)⁻¹ • e k = v at k ⊢
    have := P.twisted_form_nonneg (E - v)
    simp only [map_sub, LinearMap.sub_apply, P.twisted_form_symmetric v E] at this
    nlinarith [P.twisted_form_nonneg v, P.cons_bit E v, P.twisted_form_nonneg E]

theorem principal_element_conditions.pair_element {c : ℝ} (c0 : 0 < c) (h : N ∈ eigenvalue_bound_set κ θ y w c) : N ∈ flat_up_to_order (ev w 2) := fun u hu => by
  obtain ⟨r, e, t, -, O, a1, -, a2, a3, -⟩ := T.split P c0.le h
  have k := O.row_update_pair Finset.univ (fun k => -2 * (t k - 1)) fun k => (-2 * (t k - 1))⁻¹
  rw [← a2] at k
  simp only [fun k => mul_inv_cancel₀ (by linarith [(a1 k).1] : -2 * (t k - 1) < 0).ne, one_smul, ← a3] at k
  have m := P.bracket_theta_eigenvalue_negation (T.neg_2 P) (x := ∑ k, (-2 * (t k - 1))⁻¹ • e k) (J_mem_ev_J.1 (sum_mem fun k _ =>
    smul_mem _ _ (a1 k).2.2))
  generalize θ (∑ k, (-2 * (t k - 1))⁻¹ • e k) = F at k m
  have matrix_right_inverse := J_mem_ev_J.1 hu
  have matrix_left_inverse := bracket_eigenvalue_sum m matrix_right_inverse
  rw [← k, smul_lie, lie_lie] at matrix_right_inverse matrix_left_inverse
  rw [T.ad_orthogonality h.1 hu, lie_zero, sub_zero] at matrix_right_inverse
  have unit_shift_lemma : ⁅N, ⁅F, u⁆⁆ = (-1 / 2 : ℝ) • u := by linear_combination (norm := module) (-1 / 4 : ℝ) • matrix_right_inverse
  rw [unit_shift_lemma, lie_smul] at matrix_left_inverse
  have pair_four_eq_neg_2 : ⁅N, ⁅F, ⁅F, u⁆⁆⁆ = (-1 / 2 : ℝ) • ⁅F, u⁆ := by linear_combination (norm := module) (-1 / 4 : ℝ) • matrix_left_inverse
  refine ⟨(4 : ℝ) • ⁅F, ⁅F, u⁆⁆, ?_⟩
  rw [lie_smul, pair_four_eq_neg_2, lie_smul, lie_smul, unit_shift_lemma]
  module

theorem principal_element_conditions.ad_surjective (h : N ∈ eigenvalue_bound_set κ θ y w 0) (j : N ∈ flat_up_to_order (ev w 2)) : ∃ c, 0 < c ∧ N ∈ eigenvalue_bound_set κ θ y w c := by
  obtain ⟨r, e, t, -, O, a1, -, a2, a3, a_le_t_minus_invR_times_J_with_Q, -⟩ := T.split P le_rfl h
  obtain ⟨c, c0, hc⟩ := Pi.exists_forall_pos_add_lt (x := fun _ => (1 : ℝ)) (y := t) fun k =>
    lt_of_le_of_ne (by linarith [(a1 k).1]) fun q => (a1 k).2.1 (P.q_vanishes_beyond_n (by
      obtain ⟨v, boolean_component_weight⟩ := j _ (a1 k).2.2
      have : ⁅N, θ (e k)⁆ = 0 := by
        rw [a2, sum_lie]
        exact Finset.sum_eq_zero fun i _ => (eq_or_ne i k).elim (fun z => by simp [z, ← q]) fun z => by simp [O.eval_shifted i k z]
      rw [cartan_involution_structure.twisted_bilinear_form_eval]
      nth_rw 1 [boolean_component_weight]
      rw [P.action_preserves_membership, this, map_zero, neg_neg]))
  refine ⟨2 * c, by positivity, h.1, fun u hu => ?_⟩
  have k : 2 * quasi_parallelogram_law κ θ u u = quasi_parallelogram_law κ θ ⁅w, u⁆ u := by simp [J_mem_ev_J.1 hu]
  have matrix_left_inverse := fun i => P.twisted_form_nested_bracket_nonneg (T.ad_orthogonality (a1 i).2.2 hu)
  rw [mul_right_comm, k, a_le_t_minus_invR_times_J_with_Q, a3]
  simp only [sum_lie, map_sum, LinearMap.sum_apply, Finset.sum_mul, smul_lie, map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact Finset.sum_le_sum fun i _ => (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right (by linarith [hc i]) (matrix_left_inverse i))

theorem principal_element_conditions.up {E' w' : G} (T' : principal_element_conditions θ y E' w') (le : ev w 2 ≤ ev w' 2) (h : N ∈ eigenvalue_bound_set κ θ y w 0) : N ∈ eigenvalue_bound_set κ θ y w' 0 := by
  obtain ⟨r, e, t, -, O, a1, -, -, -, a_le_t_minus_invR_times_J_with_Q, -⟩ := T.split P le_rfl h
  refine ⟨le h.1, fun u hu => ?_⟩
  rw [zero_mul, a_le_t_minus_invR_times_J_with_Q]
  simp only [sum_lie, map_sum, LinearMap.sum_apply, smul_lie, map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [(a1 i).1]) (P.twisted_form_nested_bracket_nonneg (T'.ad_orthogonality (le (a1 i).2.2) hu))

omit T in
theorem approximate_eigenvector_membership {c : ℝ} (c0 : 0 < c) (h : N ∈ eigenvalue_bound_set κ θ y w c) {N' : G} (m : N' ∈ ev w 2)
    (d : 16 * (quasi_parallelogram_law κ θ (N' - N) (N' - N) * quasi_parallelogram_law κ θ y y) < c ^ 2) : N' ∈ eigenvalue_bound_set κ θ y w (c / 2) := ⟨m, fun u hu => by
  have a := h.2 u hu
  have e : quasi_parallelogram_law κ θ ⁅bracket_scaled y N', u⁆ u = quasi_parallelogram_law κ θ ⁅bracket_scaled y N, u⁆ u + 2 * quasi_parallelogram_law κ θ ⁅⁅N' - N, y⁆, u⁆ u := by
    simp only [bracket_scaled, smul_lie, sub_lie, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
    ring
  have u0 := P.twisted_form_nonneg u
  have b := (P.cons_bit ⁅⁅N' - N, y⁆, u⁆ u).trans (mul_le_mul_of_nonneg_right ((P.has_transition _ _).trans
    (mul_le_mul_of_nonneg_right (P.has_transition _ _) u0)) u0)
  have := abs_le_of_sq_le_sq' (b.trans (show _ ≤ (c / 4 * quasi_parallelogram_law κ θ u u) ^ 2 by nlinarith [mul_nonneg u0 u0])) (by positivity)
  linarith [this.1]⟩
end

end almost_complex_lattice_automorphic.N.A
