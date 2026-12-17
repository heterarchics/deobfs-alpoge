import Proofs.spectral_sl2_analytic_2

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Complex
namespace ideal_saturation_main_theorems.spectral_sl2_analytic.field_torsion_bound
variable {F V ι : Type} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [NormedAddCommGroup V] [NormedSpace ℂ V]
  (e : F →L[ℂ] V →L[ℂ] V) (quadratic_form_gamma_determinant : V)
def permutation_coding_structure : Prop := ∀ W : Submodule ℂ V, quadratic_form_gamma_determinant ∈ W → (∀ ξ, ∀ u ∈ W, e ξ u ∈ W) → W = ⊤
def intertwiner_with_shift (D : V →L[ℂ] V) (φ : F → F) : Prop := D quadratic_form_gamma_determinant = 0 ∧ ∀ ξ, D * e ξ - e ξ * D = e (φ ξ)
def antiderivation_with_scalar (K : V →L[ℂ] V) (l : F → ℂ) : Prop := K quadratic_form_gamma_determinant = 0 ∧ ∀ ξ, e ξ * K + K * e ξ = l ξ • 1
variable {e quadratic_form_gamma_determinant} {D D' K K' Γ : V →L[ℂ] V} {φ φ' : F → F} {l l' : F → ℂ}

theorem T_uniqueness (c : permutation_coding_structure e quadratic_form_gamma_determinant) {Z : V →L[ℂ] V} (h0 : Z quadratic_form_gamma_determinant = 0) (h : ∀ ξ, ∃ Y : V →L[ℂ] V, Z * e ξ = Y * Z) : Z = 0 :=
  ContinuousLinearMap.ext fun u => (c Z.ker h0 fun ξ u m => by
    obtain ⟨Y, a⟩ := h ξ
    exact (DFunLike.congr_fun a u).trans ((congrArg Y m).trans (map_zero Y))).ge Submodule.mem_top
theorem padic_alg_cl_nat_cast (c : permutation_coding_structure e quadratic_form_gamma_determinant) (a : intertwiner_with_shift e quadratic_form_gamma_determinant D φ) (b : intertwiner_with_shift e quadratic_form_gamma_determinant D' φ') {ψ : F → F} (g_at_base : Γ quadratic_form_gamma_determinant = quadratic_form_gamma_determinant) (g : ∀ ξ, Γ * e ξ = e (ψ ξ) * Γ)
    (h : ∀ ξ, ψ (φ ξ) = φ' (ψ ξ)) : Γ * D = D' * Γ := sub_eq_zero.1 <| T_uniqueness c (by simp [a.1, b.1, g_at_base]) fun ξ => ⟨e (ψ ξ), by
  have := g (φ ξ)
  rw [h] at this
  linear_combination (norm := skip) Γ * a.2 ξ - b.2 (ψ ξ) * Γ + this + g ξ * D - D' * g ξ
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, zero_mul, mul_zero]
  abel⟩
theorem intertwiner_with_shift.ext (c : permutation_coding_structure e quadratic_form_gamma_determinant) (a : intertwiner_with_shift e quadratic_form_gamma_determinant D φ) (b : intertwiner_with_shift e quadratic_form_gamma_determinant D' φ') (h : ∀ ξ, φ ξ = φ' ξ) : D = D' := by
  simpa using padic_alg_cl_nat_cast (Γ := 1) (ψ := id) c a b rfl (fun _ => rfl) h
theorem intertwiner_with_shift.congr (a : intertwiner_with_shift e quadratic_form_gamma_determinant D φ) (h : ∀ ξ, φ ξ = φ' ξ) : intertwiner_with_shift e quadratic_form_gamma_determinant D φ' := funext h ▸ a
theorem intertwiner_with_shift.add (a : intertwiner_with_shift e quadratic_form_gamma_determinant D φ) (b : intertwiner_with_shift e quadratic_form_gamma_determinant D' φ') : intertwiner_with_shift e quadratic_form_gamma_determinant (D + D') fun ξ => φ ξ + φ' ξ :=
  ⟨by simp [a.1, b.1], fun ξ => by rw [map_add, ← a.2, ← b.2]; noncomm_ring⟩
theorem intertwiner_with_shift.smul (a : intertwiner_with_shift e quadratic_form_gamma_determinant D φ) (c : ℂ) : intertwiner_with_shift e quadratic_form_gamma_determinant (c • D) fun ξ => c • φ ξ :=
  ⟨by simp [a.1], fun ξ => by rw [map_smul, ← a.2, smul_sub, smul_mul_assoc, mul_smul_comm]⟩
theorem intertwiner_with_shift.int_neg_primrec (a : intertwiner_with_shift e quadratic_form_gamma_determinant D φ) : intertwiner_with_shift e quadratic_form_gamma_determinant (-D) fun ξ => -φ ξ := by simpa using a.smul (-1)
theorem intertwiner_with_shift.implication (a : intertwiner_with_shift e quadratic_form_gamma_determinant D φ) (b : intertwiner_with_shift e quadratic_form_gamma_determinant D' φ') : intertwiner_with_shift e quadratic_form_gamma_determinant (D * D' - D' * D) fun ξ => φ (φ' ξ) - φ' (φ ξ) :=
  ⟨by simp [a.1, b.1], fun ξ => by rw [map_sub, ← a.2, ← b.2, ← b.2, ← a.2]; noncomm_ring⟩
theorem intertwiner_with_shift.G_sum [Fintype ι] {D : ι → V →L[ℂ] V} {φ : ι → F → F} (a : ∀ j, intertwiner_with_shift e quadratic_form_gamma_determinant (D j) (φ j)) : intertwiner_with_shift e quadratic_form_gamma_determinant (∑ j, D j) fun ξ => ∑ j, φ j ξ :=
  ⟨by simp [fun j => (a j).1], fun ξ => by simp only [map_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, fun j => (a j).2 ξ]⟩
theorem antiderivation_with_scalar.mul (e_anticommutation : ∀ ξ ζ, e ξ * e ζ + e ζ * e ξ = 0) (a : antiderivation_with_scalar e quadratic_form_gamma_determinant K l) (ζ : F) : intertwiner_with_shift e quadratic_form_gamma_determinant (e ζ * K) fun ξ => l ξ • ζ :=
  ⟨by simp [a.1], fun ξ => by
    rw [map_smul]
    linear_combination (norm := skip) e ζ * a.2 ξ - e_anticommutation ξ ζ * K
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, zero_mul, mul_zero]
    abel⟩
theorem antiderivation_with_scalar.ext (c : permutation_coding_structure e quadratic_form_gamma_determinant) (a : antiderivation_with_scalar e quadratic_form_gamma_determinant K l) (b : antiderivation_with_scalar e quadratic_form_gamma_determinant K' l') (h : ∀ ξ, l ξ = l' ξ) : K = K' :=
  sub_eq_zero.1 <| T_uniqueness c (by simp [a.1, b.1]) fun ξ => ⟨-e ξ, by
    linear_combination (norm := skip) a.2 ξ - b.2 ξ
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, zero_mul, mul_zero]
    rw [h]
    abel⟩
theorem antiderivation_with_scalar.subst_scalar_commute (a : antiderivation_with_scalar e quadratic_form_gamma_determinant K l) (b : antiderivation_with_scalar e quadratic_form_gamma_determinant K' l') (s t : ℂ) : antiderivation_with_scalar e quadratic_form_gamma_determinant (s • (K + t • K')) fun ξ => s * (l ξ + t * l' ξ) :=
  ⟨by simp [a.1, b.1], fun ξ => by
    linear_combination (norm := skip) s • a.2 ξ + (s * t) • b.2 ξ
    simp only [mul_add (e ξ), add_mul _ _ (e ξ), smul_mul_assoc, mul_smul_comm]
    module⟩
theorem antiderivation_with_scalar.G_sum [Fintype ι] {K : ι → V →L[ℂ] V} {l : ι → F → ℂ} (a : ∀ j, antiderivation_with_scalar e quadratic_form_gamma_determinant (K j) (l j)) (w : ι → ℂ) :
    antiderivation_with_scalar e quadratic_form_gamma_determinant (∑ j, w j • K j) fun ξ => ∑ j, l j ξ * w j :=
  ⟨by simp [fun j => (a j).1], fun ξ => by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, smul_mul_assoc, mul_smul_comm, ← smul_add, fun j => (a j).2 ξ,
      Finset.sum_smul, smul_smul, mul_comm]⟩
theorem antiderivation_with_scalar.wt (c : permutation_coding_structure e quadratic_form_gamma_determinant) (b : antiderivation_with_scalar e quadratic_form_gamma_determinant K l) (a : intertwiner_with_shift e quadratic_form_gamma_determinant D φ) (s : ℂ) (h : ∀ ξ, l (φ ξ) = -s * l ξ) : D * K - K * D = s • K :=
  sub_eq_zero.1 <| T_uniqueness c (by simp [a.1, b.1]) fun ξ => ⟨-e ξ, by
    have := b.2 (φ ξ)
    rw [h, ← a.2] at this
    linear_combination (norm := skip) D * b.2 ξ - b.2 ξ * D - this - s • b.2 ξ
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, zero_mul, mul_zero]
    module⟩
theorem poly_aeval {X : V →L[ℂ] V} {c : ℂ} (a : D * X - X * D = c • X) (s : ℂ) : (D - s • 1) * X - X * (D - s • 1) = c • X := by
  rw [← a]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, zero_mul, mul_zero]
  abel
theorem ac {x x' y y' : V →L[ℂ] V} (a : x * y + y * x = 0) (b : x * y' + y' * x = 0) (c : x' * y + y * x' = 0) (d : x' * y' + y' * x' = 0)
    (r s t u : ℂ) : r • (x + s • x') * t • (y + u • y') + t • (y + u • y') * r • (x + s • x') = 0 := by
  linear_combination (norm := skip) (r * t) • a + (r * t * u) • b + (r * t * s) • c + (r * t * s * u) • d
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, zero_mul, mul_zero]
  module
theorem power_product_in {x y : V →L[ℂ] V} (a : x * y + y * x = 0) {u : V} (b : y u = 0) : y (x u) = 0 := by simpa [b] using DFunLike.congr_fun a u
theorem self {x : V →L[ℂ] V} (a : x * x + x * x = 0) (u : V) : x (x u) = 0 := by
  simpa [← two_smul ℂ] using DFunLike.congr_fun a u
theorem mapped_generator (h0 : D quadratic_form_gamma_determinant = 0) (L : List (V →L[ℂ] V)) (h : ∀ x ∈ L, D * x - x * D = x) : D (L.prod quadratic_form_gamma_determinant) = (L.length : ℂ) • L.prod quadratic_form_gamma_determinant := by
  induction L with
  | nil => simpa using h0
  | cons x L ih =>
    have a := DFunLike.congr_fun (h x List.mem_cons_self) (L.prod quadratic_form_gamma_determinant)
    simp only [_root_.sub_apply, mul_apply_eq_comp, ih fun y m => h y (List.mem_cons_of_mem _ m), map_smul] at a
    simp only [List.prod_cons, mul_apply_eq_comp, List.length_cons, Nat.cast_succ, add_smul, one_smul]
    exact sub_eq_iff_eq_add'.1 a
theorem anticommuting_kernel_product (L : List (V →L[ℂ] V)) (h : ∀ x ∈ L, x * K + K * x = 0) (h0 : K quadratic_form_gamma_determinant = 0 ∨ K ∈ L) : K (L.prod quadratic_form_gamma_determinant) = 0 := by
  induction L with
  | nil => simpa using h0
  | cons x L ih =>
    by_cases a : K = x
    · subst a
      exact self (h K List.mem_cons_self) _
    · exact power_product_in (h x List.mem_cons_self) (ih (fun y m => h y (List.mem_cons_of_mem _ m)) (h0.imp_right fun m => (List.mem_cons.1 m).resolve_left a))
theorem eigenvector_one_dim (c : permutation_coding_structure e quadratic_form_gamma_determinant) (a : intertwiner_with_shift e quadratic_form_gamma_determinant D id) {v : V} (h : D v = 0) : ∃ s : ℂ, v = s • quadratic_form_gamma_determinant := by
  obtain ⟨H, hH⟩ : ∃ H : Module.End ℂ V, ∀ u, H u = D u := ⟨D, fun _ => rfl⟩
  have key : ∀ ξ (k : ℕ), H.eigenspace k ≤ (⨆ k : ℕ, H.eigenspace (k + 1 : ℕ)).comap (e ξ : V →ₗ[ℂ] V) := fun ξ k u m => by
    refine Submodule.mem_iSup_of_mem k ?_
    rw [Module.End.mem_eigenspace_iff, hH] at *
    have := DFunLike.congr_fun (a.2 ξ) u
    simp only [_root_.sub_apply, mul_apply_eq_comp, m, map_smul, id] at this
    rw [Nat.cast_succ, add_smul, one_smul]
    exact sub_eq_iff_eq_add'.1 this
  have top := c ((ℂ ∙ quadratic_form_gamma_determinant) ⊔ ⨆ k : ℕ, H.eigenspace (k + 1 : ℕ)) (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) fun ξ u m =>
    Submodule.mem_sup_right (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 (key ξ 0 (by simp [hH, a.1]))) (iSup_le fun k => key ξ _) m)
  obtain ⟨_, m, w, m', rfl⟩ := Submodule.mem_sup.1 (top.ge (Submodule.mem_top (x := v)))
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 m
  refine ⟨s, add_eq_left.2 (Submodule.disjoint_def.1 (H.eigenspaces_iSupIndep 0) w (by simpa [hH, a.1] using h) ?_)⟩
  exact (iSup_le fun k => le_iSup₂_of_le (f := fun μ (_ : μ ≠ 0) => H.eigenspace μ) ((k + 1 : ℕ) : ℂ) (Nat.cast_ne_zero.2 k.succ_ne_zero) le_rfl : _ ≤ _) m'
theorem span_single {a a' b' : ι → V →L[ℂ] V} (v : ∀ u, (∀ j, a' j u = 0) → (∀ j, b' j u = 0) → ∃ s : ℂ, u = s • quadratic_form_gamma_determinant) (h1 : ∀ j, a j * a' j + a' j * a j = 1)
    (h2 : ∀ j k, j ≠ k → a' j * a k + a k * a' j = 0) (h3 : ∀ j k, a' j * a' k + a' k * a' j = 0) (h4 : ∀ j k, a' j * b' k + b' k * a' j = 0)
    (L : List ι) (n : L.Nodup) : ∀ u, (∀ j ∈ L, a j u = 0) → (∀ j ∉ L, a' j u = 0) → (∀ j, b' j u = 0) → ∃ s : ℂ, u = s • (L.map a).prod quadratic_form_gamma_determinant := by
  induction L with
  | nil => exact fun u _ x y => v u (fun j => x j List.not_mem_nil) y
  | cons j L ih =>
    intro u x y z
    obtain ⟨n1, real_combined_power_bound⟩ := List.nodup_cons.1 n
    obtain ⟨s, hs⟩ := ih real_combined_power_bound (a' j u) (fun k m => power_product_in (h2 j k fun q => n1 (q ▸ m)) (x k (List.mem_cons_of_mem _ m))) (fun k m => by
      by_cases q : k = j
      · exact q ▸ self (h3 k k) u
      · exact power_product_in (h3 j k) (y k fun r => (List.mem_cons.1 r).elim q m)) fun k => power_product_in (h4 j k) (z k)
    exact ⟨s, by simpa [x j List.mem_cons_self, hs] using (DFunLike.congr_fun (h1 j) u).symm⟩

def adjoint_pair_cyclic_intertwiner_eigenvector (q : V →L⋆[ℂ] V →L[ℂ] ℂ) (X Y : V →L[ℂ] V) : Prop := ∀ u v, q (X u) v = q u (Y v)
variable {q : V →L⋆[ℂ] V →L[ℂ] ℂ} {X X' Y Y' : V →L[ℂ] V}
theorem adjoint_pair_cyclic_intertwiner_eigenvector.mul (a : adjoint_pair_cyclic_intertwiner_eigenvector q X Y) (b : adjoint_pair_cyclic_intertwiner_eigenvector q X' Y') : adjoint_pair_cyclic_intertwiner_eigenvector q (X * X') (Y' * Y) := fun u v => (a _ v).trans (b u _)
theorem adjoint_pair_cyclic_intertwiner_eigenvector.sub_2 (a : adjoint_pair_cyclic_intertwiner_eigenvector q X Y) (b : adjoint_pair_cyclic_intertwiner_eigenvector q X' Y') : adjoint_pair_cyclic_intertwiner_eigenvector q (X - X') (Y - Y') := fun u v => by simp [a u v, b u v]
theorem adjoint_pair_cyclic_intertwiner_eigenvector.G_sum [Fintype ι] {X Y : ι → V →L[ℂ] V} (a : ∀ j, adjoint_pair_cyclic_intertwiner_eigenvector q (X j) (Y j)) : adjoint_pair_cyclic_intertwiner_eigenvector q (∑ j, X j) (∑ j, Y j) := fun u v => by simp [fun j => a j u v]
theorem adjoint_pair_cyclic_intertwiner_eigenvector.pair_of_fin2 (a : adjoint_pair_cyclic_intertwiner_eigenvector q X X) (b : adjoint_pair_cyclic_intertwiner_eigenvector q Y Y) : adjoint_pair_cyclic_intertwiner_eigenvector q ((1 / 2 : ℂ) • (X - I • Y)) ((1 / 2 : ℂ) • (X + I • Y)) ∧
    adjoint_pair_cyclic_intertwiner_eigenvector q ((1 / 2 : ℂ) • (X + I • Y)) ((1 / 2 : ℂ) • (X - I • Y)) := by
  constructor <;> intro u v <;> simp [a u v, b u v, map_ofNat, sub_eq_add_neg]

variable {n : ℕ} (ξ : (Fin n → ℂ) →L[ℝ] ℂ) (w : Fin n → ℂ)
def approximation_transfer_3 (s : ℂ) : (Fin n → ℂ) →L[ℝ] ℂ := (1 / 2 : ℂ) • (ξ + s • ξ ∘L (I • ContinuousLinearMap.id ℝ _))
theorem half_xi_plus_s_i_apply (s : ℂ) : approximation_transfer_3 ξ s w = 1 / 2 * (ξ w + s * ξ (I • w)) := rfl
theorem support_interval : I • I • w = -w := by rw [smul_smul, I_mul_I, neg_one_smul]
theorem sum_is_type_fn (c : ℂ) : ξ (c • w) = c.re * ξ w + c.im * ξ (I • w) := by
  have : c • w = c.re • w + c.im • I • w := funext fun j => by
    simp only [Pi.add_apply, Pi.smul_apply, real_smul, smul_eq_mul]
    linear_combination -(re_add_im c) * w j
  rw [this, map_add, map_smul, map_smul, real_smul, real_smul]
theorem half_xi_neg_I_rotation : approximation_transfer_3 ξ (-I) (I • w) = I * approximation_transfer_3 ξ (-I) w ∧ approximation_transfer_3 ξ I (I • w) = -I * approximation_transfer_3 ξ I w := by
  simp only [half_xi_plus_s_i_apply, support_interval, map_neg]
  constructor <;> linear_combination 1 / 2 * ξ (I • w) * I_mul_I
theorem decode_list_nat : ∑ j, approximation_transfer_3 ξ (-I) (Pi.single j 1) * w j = approximation_transfer_3 ξ (-I) w ∧ ∑ j, approximation_transfer_3 ξ I (Pi.single j 1) * starRingEnd ℂ (w j) = approximation_transfer_3 ξ I w := by
  constructor <;> conv_rhs => rw [pi_eq_sum_univ' w, map_sum]
  all_goals refine Finset.sum_congr rfl fun j _ => ?_
  · rw [sum_is_type_fn, (half_xi_neg_I_rotation _ _).1]
    linear_combination -(re_add_im (w j)) * approximation_transfer_3 ξ (-I) (Pi.single j 1)
  · rw [sum_is_type_fn, (half_xi_neg_I_rotation _ _).2, ← re_add_im (starRingEnd ℂ (w j)), conj_re, conj_im, ofReal_neg]
    ring

theorem eq_eval (j : Fin n) : eval_composed_with_w_is_zero j w = w j := rfl
theorem is_complex_conjugate : conjugate_clm ξ w = starRingEnd ℂ (ξ w) := rfl
theorem I_anticommute (X : E n →L[ℝ] E n) : P_monotone_decreasing X (I • w) = -(I • P_monotone_decreasing X w) := by
  show (1 / 2 : ℝ) • (X (I • w) + I • X (I • I • w)) = -(I • (1 / 2 : ℝ) • (X w + I • X (I • w)))
  rw [support_interval, map_neg, smul_comm I, smul_add I, support_interval, ← smul_neg, smul_neg I]
  congr 1
  abel
theorem option_elim_selector (j : Fin n) : approximation_transfer_3 (eval_composed_with_w_is_zero j) (-I) w = w j ∧ approximation_transfer_3 (eval_composed_with_w_is_zero j) I w = 0 ∧ approximation_transfer_3 (conjugate_clm (eval_composed_with_w_is_zero j)) (-I) w = 0 ∧ approximation_transfer_3 (conjugate_clm (eval_composed_with_w_is_zero j)) I w = starRingEnd ℂ (w j) := by
  simp only [half_xi_plus_s_i_apply, is_complex_conjugate, eq_eval, Pi.smul_apply, smul_eq_mul, map_mul, conj_I]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination -1 / 2 * w j * I_mul_I
  · linear_combination 1 / 2 * w j * I_mul_I
  · linear_combination 1 / 2 * starRingEnd ℂ (w j) * I_mul_I
  · linear_combination -1 / 2 * starRingEnd ℂ (w j) * I_mul_I
variable (G : clifford_module_structure n V) (X : E n →L[ℝ] E n)
theorem G_real_part_formula : G.term_inv w = (1 / 2 : ℂ) • (G.i w + -I • G.i (I • w)) := by rw [clifford_module_structure.term_inv, neg_smul, sub_eq_add_neg]
theorem G_i_w_is_eval : antiderivation_with_scalar G.e G.quadratic_form_gamma_determinant (G.i w) fun ξ => ξ w := ⟨G.gamma_det_vanishes w, fun ξ => G.block_index_injection ξ w⟩
theorem a1_2 : antiderivation_with_scalar G.e G.quadratic_form_gamma_determinant (G.term_inv w) fun ξ => approximation_transfer_3 ξ (-I) w := G_real_part_formula w G ▸ (G_i_w_is_eval w G).subst_scalar_commute (G_i_w_is_eval _ G) _ _
theorem fourier_transform_w_identity : antiderivation_with_scalar G.e G.quadratic_form_gamma_determinant (G.i_component_plus w) fun ξ => approximation_transfer_3 ξ I w := (G_i_w_is_eval w G).subst_scalar_commute (G_i_w_is_eval _ G) _ _
theorem fourier_transform_sum_a_identity : intertwiner_with_shift G.e G.quadratic_form_gamma_determinant (∑ j, G.e (eval_composed_with_w_is_zero j ∘L X) * G.a' j) fun ξ => approximation_transfer_3 ξ (-I) ∘L X :=
  (intertwiner_with_shift.G_sum fun j => (a1_2 _ G).mul G.e_anticommutation _).congr fun ξ => ContinuousLinearMap.ext fun y => by
    rw [_root_.sum_apply]
    exact (decode_list_nat ξ (X y)).1
theorem fourier_transform_sum_b_identity : intertwiner_with_shift G.e G.quadratic_form_gamma_determinant (∑ j, G.e (conjugate_clm (eval_composed_with_w_is_zero j) ∘L X) * G.b' j) fun ξ => approximation_transfer_3 ξ I ∘L X :=
  (intertwiner_with_shift.G_sum fun j => (fourier_transform_w_identity _ G).mul G.e_anticommutation _).congr fun ξ => ContinuousLinearMap.ext fun y => by
    rw [_root_.sum_apply]
    exact (decode_list_nat ξ (X y)).2
theorem exponent_phase : intertwiner_with_shift G.e G.quadratic_form_gamma_determinant (G.shift_deriv X) fun ξ => ξ ∘L X := by
  rw [clifford_module_structure.shift_deriv, Finset.sum_add_distrib]
  refine ((fourier_transform_sum_a_identity G X).add (fourier_transform_sum_b_identity G X)).congr fun ξ => ContinuousLinearMap.ext fun y => ?_
  show approximation_transfer_3 ξ (-I) (X y) + approximation_transfer_3 ξ I (X y) = ξ (X y)
  simp only [half_xi_plus_s_i_apply]
  ring
theorem fourier_transform_of_N : intertwiner_with_shift G.e G.quadratic_form_gamma_determinant G.N fun ξ => -I • ξ ∘L complex_structure_I n := by
  rw [clifford_module_structure.N, Finset.sum_sub_distrib, sub_eq_add_neg]
  refine ((fourier_transform_sum_a_identity G (.id ℝ _)).add (fourier_transform_sum_b_identity G (.id ℝ _)).int_neg_primrec).congr fun ξ => ContinuousLinearMap.ext fun y => ?_
  show approximation_transfer_3 ξ (-I) y + -approximation_transfer_3 ξ I y = -I * ξ (I • y)
  simp only [half_xi_plus_s_i_apply]
  ring
theorem transform_neg_I_smul_composition : approximation_transfer_3 (-I • ξ ∘L complex_structure_I n) (-I) w = approximation_transfer_3 ξ (-I) w ∧ approximation_transfer_3 (-I • ξ ∘L complex_structure_I n) I w = -approximation_transfer_3 ξ I w := by
  have : ∀ y, (-I • ξ ∘L complex_structure_I n) y = -I * ξ (I • y) := fun _ => rfl
  simp only [half_xi_plus_s_i_apply, this, support_interval, map_neg]
  constructor
  · linear_combination -1 / 2 * ξ w * I_mul_I
  · linear_combination 1 / 2 * ξ w * I_mul_I
theorem box_h_component : G.h = G.shift_deriv (.id ℝ _) - (n : ℂ) • 1 := by
  rw [clifford_module_structure.h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, Nat.cast_smul_eq_nsmul]
  rfl
theorem commutator_N_a_j (j : Fin n) : G.N * G.a j - G.a j * G.N = G.a j := ((fourier_transform_of_N G).2 _).trans (congrArg G.e (ContinuousLinearMap.ext fun y => by
  show -I * (I * y j) = y j
  linear_combination -y j * I_mul_I))
theorem sc_reaches_class (j : Fin n) : G.N * G.b j - G.b j * G.N = (-1 : ℂ) • G.b j := ((fourier_transform_of_N G).2 _).trans ((congrArg G.e (ContinuousLinearMap.ext fun y => by
  show -I * starRingEnd ℂ (I * y j) = -1 * starRingEnd ℂ (y j)
  rw [map_mul, conj_I]
  linear_combination starRingEnd ℂ (y j) * I_mul_I)).trans (map_smul _ _ _))
theorem enumerate_c_and_d (j : Fin n) : G.a j * G.a' j + G.a' j * G.a j = 1 := ((a1_2 _ G).2 _).trans (by simp [(option_elim_selector _ j).1])
theorem local_pairing_log (j : Fin n) : G.b j * G.b' j + G.b' j * G.b j = 1 := ((fourier_transform_w_identity _ G).2 _).trans (by simp [(option_elim_selector _ j).2.2.2])
theorem q_separates_w_and : adjoint_pair_cyclic_intertwiner_eigenvector G.q (G.term_inv w) (G.i_component_plus w) ∧ adjoint_pair_cyclic_intertwiner_eigenvector G.q (G.i_component_plus w) (G.term_inv w) := adjoint_pair_cyclic_intertwiner_eigenvector.pair_of_fin2 (G.adjusted_quadratic_form _) (G.adjusted_quadratic_form _)
end ideal_saturation_main_theorems.spectral_sl2_analytic.field_torsion_bound

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
open field_torsion_bound
theorem main_implication_chain_spectral_sl2_analytic_7 : complex_structure_axioms → Gamma_properties → clifford_module_axioms := by
  intro loc_additive _ n V _ _ _ G
  have c : permutation_coding_structure G.e G.quadratic_form_gamma_determinant := G.cyc
  have d1 := exponent_phase G (.id ℝ _)
  have mem : ∀ {p : (V →L[ℂ] V) → Prop}, (∀ j, p (G.a j)) → ∀ x ∈ List.ofFn fun j => G.e (eval_composed_with_w_is_zero j), p x := fun h => List.forall_mem_ofFn_iff.2 h
  refine ⟨fun ξ w => ⟨((a1_2 w G).2 ξ).trans (by simp only [half_xi_plus_s_i_apply, neg_mul, ← sub_eq_add_neg]), (fourier_transform_w_identity w G).2 ξ, (q_separates_w_and w G).1,
      (a1_2 w G).ext c (antiderivation_with_scalar.G_sum (fun j => a1_2 _ G) w) fun ξ => (decode_list_nat ξ w).1.symm⟩, fun X => (exponent_phase G X).2, fun X => (exponent_phase G X).1,
    fun A X X' h => ⟨padic_alg_cl_nat_cast c (exponent_phase G X) (exponent_phase G X') (G.gamma_det_eq A) (G.h_gamma_equivariant A) fun ξ => congrArg (ξ ∘L ·) h, fun l => ?_⟩,
    (fourier_transform_of_N G).ext c ((exponent_phase G _).smul _) fun _ => rfl, box_h_component G, fun j => ?_, ?_, ?_, ?_,
    fun j => ⟨anticommuting_kernel_product _ (mem fun k => G.e_anticommutation _ _) (.inr (List.mem_ofFn.2 ⟨j, rfl⟩)), anticommuting_kernel_product _ (mem fun k => ((fourier_transform_w_identity _ G).2 _).trans (by simp [(option_elim_selector _ k).2.1])) (.inl (fourier_transform_w_identity _ G).1)⟩,
    fun u h => ?_, fun X => ⟨((fourier_transform_of_N G).implication (fourier_transform_sum_a_identity G _)).ext c ((fourier_transform_sum_a_identity G _).smul _) fun ξ => ContinuousLinearMap.ext fun y => ?_, ?_,
      ((exponent_phase G _).smul _).ext c (((fourier_transform_sum_a_identity G _).add (fourier_transform_sum_b_identity G _).int_neg_primrec).smul _) fun ξ => ContinuousLinearMap.ext fun y => ?_⟩⟩
  · have a : ∀ y, P_monotone_decreasing X (A y) = A (P_monotone_decreasing X' y) := DFunLike.congr_fun
      ((((loc_additive n).1 A l).2.2.2.1 X).2.symm.trans ((congrArg P_monotone_decreasing h).trans (((loc_additive n).1 A l).2.2.2.1 X').1))
    have b : ∀ (ξ : E n →L[ℝ] ℂ) s, (approximation_transfer_3 ξ s ∘L P_monotone_decreasing X) ∘L A = approximation_transfer_3 (ξ ∘L A) s ∘L P_monotone_decreasing X' := fun ξ s => ContinuousLinearMap.ext fun y => by
      simp only [ContinuousLinearMap.comp_apply, half_xi_plus_s_i_apply, a, l (P_monotone_decreasing X' y)]
    exact ⟨padic_alg_cl_nat_cast c (fourier_transform_sum_a_identity G _) (fourier_transform_sum_a_identity G _) (G.gamma_det_eq A) (G.h_gamma_equivariant A) fun ξ => b ξ _,
      padic_alg_cl_nat_cast c (fourier_transform_sum_b_identity G _).int_neg_primrec (fourier_transform_sum_b_identity G _).int_neg_primrec (G.gamma_det_eq A) (G.h_gamma_equivariant A) fun ξ => (ContinuousLinearMap.neg_comp _ _).trans (congrArg Neg.neg (b ξ I))⟩
  · rw [box_h_component]
    exact ⟨(commutator_N_a_j G j).trans (one_smul _ _).symm, sc_reaches_class G j, (a1_2 _ G).wt c (fourier_transform_of_N G) _ fun ξ => by simp [(transform_neg_I_smul_composition ξ _).1, -neg_smul],
      (fourier_transform_w_identity _ G).wt c (fourier_transform_of_N G) _ fun ξ => by simp [(transform_neg_I_smul_composition ξ _).2, -neg_smul], poly_aeval ((d1.2 _).trans (one_smul _ _).symm) _, poly_aeval ((d1.2 _).trans (one_smul _ _).symm) _,
      poly_aeval ((a1_2 _ G).wt c d1 _ fun ξ => by simp) _, poly_aeval ((fourier_transform_w_identity _ G).wt c d1 _ fun ξ => by simp) _⟩
  · refine adjoint_pair_cyclic_intertwiner_eigenvector.G_sum fun j => ?_
    have e : G.a j * G.a' j - G.b j * G.b' j = G.b' j * G.b j - G.a' j * G.e (conjugate_clm (conjugate_clm (eval_composed_with_w_is_zero j))) := by
      rw [show conjugate_clm (conjugate_clm (eval_composed_with_w_is_zero j)) = eval_composed_with_w_is_zero j from ContinuousLinearMap.ext fun y => conj_conj _, eq_sub_of_add_eq (enumerate_c_and_d G j), eq_sub_of_add_eq (local_pairing_log G j)]
      exact sub_sub_sub_cancel_left _ _ _
    have := (adjoint_pair_cyclic_intertwiner_eigenvector.mul (G.root_of_unity_map (eval_composed_with_w_is_zero j)) (q_separates_w_and (Pi.single j 1) G).1).sub_2 (adjoint_pair_cyclic_intertwiner_eigenvector.mul (G.root_of_unity_map (conjugate_clm (eval_composed_with_w_is_zero j))) (q_separates_w_and (Pi.single j 1) G).2)
    exact fun u v => (this u v).trans (congrArg (fun Z : V →L[ℂ] V => G.q u (Z v)) e.symm)
  · exact (mapped_generator (fourier_transform_of_N G).1 _ (mem (commutator_N_a_j G))).trans (by rw [List.length_ofFn]; rfl)
  · rw [box_h_component]
    exact sub_eq_zero.2 ((mapped_generator d1.1 _ (mem fun j => d1.2 _)).trans (by rw [List.length_ofFn]; rfl))
  · rw [clifford_module_structure.top, List.ofFn_eq_map]
    refine span_single (a := G.a) (a' := G.a') (b' := G.b') (fun u x y => eigenvector_one_dim c d1 (by simp [clifford_module_structure.shift_deriv, x, y])) (enumerate_c_and_d G)
      (fun j k m => (add_comm _ _).trans (((a1_2 _ G).2 _).trans (by simp [(option_elim_selector _ k).1, m.symm]))) (fun j k => ?_) (fun j k => ?_) _ (List.nodup_finRange n) u
      (fun j _ => (h j).1) (fun j m => (m (List.mem_finRange j)).elim) fun j => (h j).2
    all_goals
      simp only [clifford_module_structure.a', G_real_part_formula]
      exact ac (G.ii _ _) (G.ii _ _) (G.ii _ _) (G.ii _ _) _ _ _ _
  · show -I * approximation_transfer_3 ξ (-I) (P_monotone_decreasing X (I • y)) - approximation_transfer_3 (-I • ξ ∘L complex_structure_I n) (-I) (P_monotone_decreasing X y) = -2 * approximation_transfer_3 ξ (-I) (P_monotone_decreasing X y)
    rw [I_anticommute, map_neg, (half_xi_neg_I_rotation _ _).1, (transform_neg_I_smul_composition _ _).1]
    linear_combination approximation_transfer_3 ξ (-I) (P_monotone_decreasing X y) * I_mul_I
  · rw [clifford_module_structure.b_component, ← Finset.sum_neg_distrib]
    refine adjoint_pair_cyclic_intertwiner_eigenvector.G_sum fun j => ?_
    have e : G.b' j * G.e (conjugate_clm (eval_composed_with_w_is_zero j) ∘L P_monotone_decreasing X) = -(G.e (conjugate_clm (eval_composed_with_w_is_zero j) ∘L P_monotone_decreasing X) * G.b' j) := eq_neg_of_add_eq_zero_right (((fourier_transform_w_identity _ G).2 _).trans (by
      have := (option_elim_selector (P_monotone_decreasing X (Pi.single j 1)) j).2.2.1
      simp only [half_xi_plus_s_i_apply, ContinuousLinearMap.comp_apply, I_anticommute, map_neg, mul_neg, neg_mul] at this ⊢
      rw [this, zero_smul]))
    exact e ▸ adjoint_pair_cyclic_intertwiner_eigenvector.mul (G.root_of_unity_map (eval_composed_with_w_is_zero j ∘L P_monotone_decreasing X)) (q_separates_w_and (Pi.single j 1) G).1
  · show -I * ξ (I • X y - X (I • y)) = 2 * (approximation_transfer_3 ξ (-I) (P_monotone_decreasing X y) + -approximation_transfer_3 ξ I (P_monotone_decreasing X y))
    have : I • P_monotone_decreasing X y = (1 / 2 : ℝ) • (I • X y - X (I • y)) := by
      show I • (1 / 2 : ℝ) • (X y + I • X (I • y)) = _
      rw [smul_comm, smul_add, support_interval, sub_eq_add_neg]
    simp only [half_xi_plus_s_i_apply, this, map_smul, real_smul]
    push_cast
    ring
end ideal_saturation_main_theorems.spectral_sl2_analytic
