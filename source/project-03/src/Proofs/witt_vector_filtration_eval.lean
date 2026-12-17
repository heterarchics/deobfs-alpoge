module
public import Proofs.witt_filtration_graded

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_bound_implications.bounded_pole_structure

namespace witt_vector_frobenius

open MvPolynomial valuation_weight_filtration

section h_section_13

def recursive_step_def {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S) (j : ℕ) : S :=
  step (fun k => if _h : k < j then recursive_step_def step k else 0) j
termination_by j

theorem recursive_step_unfold_witt_vector_frobenius_3 {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S)
    (reduce_polynomial_identity_to_S : ∀ e e' j, (∀ k < j, e k = e' k) → step e j = step e' j) (j : ℕ) :
    recursive_step_def step j = step (recursive_step_def step) j := by
  rw [recursive_step_def]
  exact reduce_polynomial_identity_to_S _ _ _ fun k hk => by simp [hk]

end h_section_13

section Degree

variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}

theorem alg_valuation_pow (Φ : filtered_ring_structure_witt_verschiebung_filtration K R s H) {x : R} {a : ℕ} (hx : x ∈ Φ.F a) (n : ℕ) :
    x ^ n ∈ Φ.F (n * a) := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih => rw [pow_succ, add_mul, one_mul]; exact Φ.mul ih hx

theorem eval2_preserves_filtration (Φ : filtered_ring_structure_witt_verschiebung_filtration K R s H) {Λ σ : Type} [CommRing Λ] (c : Λ →+* R)
    (hc : ∀ r, c r ∈ Φ.F 0) (x : σ → R) (hx : ∀ v, x v ∈ Φ.F 1) {Q : MvPolynomial σ Λ} {d : ℕ}
    (hQ : Q.totalDegree ≤ d) : eval₂ c x Q ∈ Φ.F d := by
  classical
  rw [eval₂_eq]
  refine Submodule.sum_mem _ fun b hb => ?_
  have H_product_rule : ∀ t : Finset σ, ∏ v ∈ t, x v ^ b v ∈ Φ.F (∑ v ∈ t, b v) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using Φ.one
    | insert v t boolean_component_weight ih =>
      rw [Finset.prod_insert boolean_component_weight, Finset.sum_insert boolean_component_weight]
      simpa using Φ.mul (alg_valuation_pow Φ (hx v) (b v)) ih
  have hle : ∑ v ∈ b.support, b v ≤ d := (le_totalDegree hb).trans hQ
  exact Φ.mono hle (by simpa using Φ.mul (hc (Q.coeff b)) (H_product_rule b.support))

theorem total_degree_pderiv_le {σ Λ : Type} [CommRing Λ] (i : σ) (Q : MvPolynomial σ Λ) :
    (pderiv i Q).totalDegree ≤ Q.totalDegree := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree hb))
  have e := tsub_add_cancel_of_le (tsub_le_self : b - Finsupp.single i 1 ≤ b)
  conv_rhs => rw [← e]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.le_add_left _ _

end Degree

section Basic

theorem witt_vector_coeff_zero_commutes (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {R : Type} [CommRing R]
    [Algebra K R] {A σ : Type} [CommRing A] [Algebra K A] (f : R →ₐ[K] A)
    (b : σ → WittVector p A) (x : σ → R) (hb : ∀ v, (b v).coeff 0 = f (x v))
    (Q : MvPolynomial σ (WittVector p K)) : (eval_witt_poly p K b Q).coeff 0 = f (eval_constant_coeff p K x Q) := by
  change WittVector.constantCoeff (eval₂ (card_le_pow_self p K A) b Q) = f.toRingHom (eval₂ _ x Q)
  rw [eval₂_comp_left, eval₂_comp_left]
  congr 1
  · ext r
    show (WittVector.map (algebraMap K A) r).coeff 0 = f (algebraMap K R (r.coeff 0))
    rw [WittVector.map_coeff, AlgHom.commutes]
  · funext v
    exact hb v

theorem truncate_coeff {p : ℕ} {S : Type} [CommRing S] (j n : ℕ) (a : WittVector p S) :
    (structure_sigma_decomposition_and_lattice.alg_ev_map j a).coeff n = if n ≤ j then a.coeff n else 0 := rfl

end Basic

section Witt

variable (p : ℕ) {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R]

variable {s : ℕ}

def witt_vector_from_option_witt_vector_frobenius_3 (y : R) (ξ : Fin s → R) (m : ℕ) (e : ℕ → mv_poly_ring_witt_verschiebung_filtration R s m) (o : Option (Fin s)) :
    WittVector p (mv_poly_ring_witt_verschiebung_filtration R s m) :=
  o.elim (one_point_coords p (C y) fun k : Fin m => e k) fun i => one_point_coords p (C (ξ i)) fun k => X (i, k)

theorem witt_vector_from_option_coeff_zero (y : R) (ξ : Fin s → R) (m : ℕ) (e : ℕ → mv_poly_ring_witt_verschiebung_filtration R s m) (o : Option (Fin s)) :
    (witt_vector_from_option_witt_vector_frobenius_3 p y ξ m e o).coeff 0 = C (o.elim y ξ) := by
  rcases o with _ | i <;> rfl

theorem witt_vector_from_option_coeff_succ_none (y : R) (ξ : Fin s → R) {m : ℕ} (e : ℕ → mv_poly_ring_witt_verschiebung_filtration R s m) {n : ℕ}
    (hn : n < m) : (witt_vector_from_option_witt_vector_frobenius_3 p y ξ m e none).coeff (n + 1) = e n := by
  show (if h : n < m then e (⟨n, h⟩ : Fin m) else 0) = e n
  simp [hn]

theorem witt_vector_from_option_coeff_succ_some (y : R) (ξ : Fin s → R) {m : ℕ} (e : ℕ → mv_poly_ring_witt_verschiebung_filtration R s m) (i : Fin s)
    {n : ℕ} (hn : n < m) : (witt_vector_from_option_witt_vector_frobenius_3 p y ξ m e (some i)).coeff (n + 1) = X (i, ⟨n, hn⟩) := by
  show (if h : n < m then (X (i, ⟨n, h⟩) : mv_poly_ring_witt_verschiebung_filtration R s m) else 0) = _
  simp [hn]

theorem witt_vector_from_option_truncate_congr (y : R) (ξ : Fin s → R) {m : ℕ} {e e' : ℕ → mv_poly_ring_witt_verschiebung_filtration R s m} {j : ℕ}
    (h : ∀ k < j, e k = e' k) (o : Option (Fin s)) :
    structure_sigma_decomposition_and_lattice.alg_ev_map j (witt_vector_from_option_witt_vector_frobenius_3 p y ξ m e o) = structure_sigma_decomposition_and_lattice.alg_ev_map j (witt_vector_from_option_witt_vector_frobenius_3 p y ξ m e' o) := by
  rcases o with _ | i
  · refine WittVector.ext fun n => ?_
    rw [truncate_coeff, truncate_coeff]
    split_ifs with hn
    · rcases n with _ | n
      · rfl
      · show (if h : n < m then e (⟨n, h⟩ : Fin m) else 0) =
          (if h : n < m then e' (⟨n, h⟩ : Fin m) else 0)
        split_ifs with hm
        · exact h n (by omega)
        · rfl
    · rfl
  · rfl

variable [Fact p.Prime] {H g : ℕ} {Φ : filtered_ring_structure_witt_verschiebung_filtration K R s H} {y : R} {ξ : Fin s → R}

def frobenius_correction_term (E : implicit_function_data_witt_verschiebung_filtration p K Φ g y ξ) (m : ℕ) (e : ℕ → mv_poly_ring_witt_verschiebung_filtration R s m) (j : ℕ) : mv_poly_ring_witt_verschiebung_filtration R s m :=
  -C (E.u ^ p ^ (j + 1)) *
    (∑ i, C (eval_constant_coeff p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i) E.P) ^ p ^ (j + 1)) *
        (witt_vector_from_option_witt_vector_frobenius_3 p y ξ m e (some i)).coeff (j + 1) +
      (eval_witt_poly p K (fun o => structure_sigma_decomposition_and_lattice.alg_ev_map j (witt_vector_from_option_witt_vector_frobenius_3 p y ξ m e o)) E.P).coeff (j + 1))

def frobenius_sequence (E : implicit_function_data_witt_verschiebung_filtration p K Φ g y ξ) (m : ℕ) : ℕ → mv_poly_ring_witt_verschiebung_filtration R s m :=
  recursive_step_def (frobenius_correction_term p E m)

theorem frobenius_correction_congr (E : implicit_function_data_witt_verschiebung_filtration p K Φ g y ξ) (m : ℕ) (e e' : ℕ → mv_poly_ring_witt_verschiebung_filtration R s m) (j : ℕ)
    (h : ∀ k < j, e k = e' k) : frobenius_correction_term p E m e j = frobenius_correction_term p E m e' j := by
  unfold frobenius_correction_term
  have ht : (fun o => structure_sigma_decomposition_and_lattice.alg_ev_map j (witt_vector_from_option_witt_vector_frobenius_3 p y ξ m e o)) = fun o => structure_sigma_decomposition_and_lattice.alg_ev_map j (witt_vector_from_option_witt_vector_frobenius_3 p y ξ m e' o) :=
    funext (witt_vector_from_option_truncate_congr p y ξ h)
  rw [ht]
  rfl

theorem frobenius_sequence_fixed_point (E : implicit_function_data_witt_verschiebung_filtration p K Φ g y ξ) (m j : ℕ) :
    frobenius_sequence p E m j = frobenius_correction_term p E m (frobenius_sequence p E m) j :=
  recursive_step_unfold_witt_vector_frobenius_3 _ (frobenius_correction_congr p E m) j

theorem eval_coefficient_filter_bound (hW : witt_filtration_transfer_statement p) (hT : multivariate_polynomial_filtration_bound) [CharP R p] (E : implicit_function_data_witt_verschiebung_filtration p K Φ g y ξ)
    {α : ℕ} (hα : 8 * g ≤ α) (hg : 0 < g) {m : ℕ} (Ψ : step_function_structure_entropy_decomposition_determinant (mv_poly_ring_witt_verschiebung_filtration R s m)) (h_psi_prop_2 : Monotone Ψ.F)
    (hC : ∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D)
    (hX : ∀ v : Fin s × Fin m, X v ∈
      Ψ.F ((α * ((v.2 : ℕ) + 1) - degree_weight_function_witt_verschiebung_filtration g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    (e : ℕ → mv_poly_ring_witt_verschiebung_filtration R s m) {j : ℕ} (hj : j < m)
    (he : ∀ k < j, e k ∈ Ψ.F ((α * (k + 1) - 3 * g : ℤ) * (p : ℤ) ^ (k + 1))) :
    (eval_witt_poly p K (fun o => structure_sigma_decomposition_and_lattice.alg_ev_map j (witt_vector_from_option_witt_vector_frobenius_3 p y ξ m e o)) E.P).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1)) := by
  classical
  obtain ⟨⟨Ψ₁, psi_component, h_next_bound⟩, hI₁, h_derivation_rule⟩ := hW (mv_poly_ring_witt_verschiebung_filtration R s m) Ψ α (j + 1) h_psi_prop_2
  obtain ⟨⟨h_val_order, h_valuation_6, h_decomp_4⟩, hI₀, -⟩ := hW (mv_poly_ring_witt_verschiebung_filtration R s m) Ψ 0 (j + 1) h_psi_prop_2
  have hp : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
  have coeff_filter : ∀ (γ : ℤ) w, coeff_in_filter_scaled Ψ γ (j + 1) w → w ∈ Ψ₁.F γ := fun γ w h => (h_next_bound γ w).2 (hI₁ γ w h).1
  have coeff_filter_subset : ∀ (γ : ℤ) w, coeff_in_filter_scaled Ψ γ (j + 1) w → w ∈ h_val_order.F γ := fun γ w h => (h_decomp_4 γ w).2 (hI₀ γ w h).1
  have shift : ∀ (γ : ℤ) w, coeff_in_filter_scaled Ψ γ (j + 1) w → w.coeff 0 = 0 → w ∈ Ψ₁.F (γ - α) :=
    fun γ w h h0 => (h_next_bound _ w).2 ((hI₁ γ w h).2 h0)
  have coeff_in_filter_succ : ∀ (γ : ℤ) w, w ∈ h_val_order.F γ → coeff_in_filter_scaled Ψ γ (j + 1) w := fun γ w h k hk => by
    simpa using (h_decomp_4 γ w).1 h k hk
  have h_valuation_order : ∀ (γ : ℤ) (t : mv_poly_ring_witt_verschiebung_filtration R s m), t ∈ Ψ.F γ →
      coeff_in_filter_scaled Ψ γ (j + 1) (WittVector.teichmuller p t) := by
    intro γ t ht k _
    rcases k with _ | k
    · simpa using ht
    · simp
  have hcst : ∀ r : WittVector p K, coeff_in_filter_scaled Ψ 0 (j + 1) (card_le_pow_self p K (mv_poly_ring_witt_verschiebung_filtration R s m) r) := by
    intro r k _
    rw [zero_mul, card_le_pow_self, WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    have hr : algebraMap K R (r.coeff k) ∈ Φ.F 0 := by
      rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ Φ.one
    simpa using hC 0 _ hr
  have hc₁ : ∀ r, card_le_pow_self p K (mv_poly_ring_witt_verschiebung_filtration R s m) r ∈ Ψ₁.F 0 := fun r => coeff_filter 0 _ (hcst r)
  have hc₀ : ∀ r, card_le_pow_self p K (mv_poly_ring_witt_verschiebung_filtration R s m) r ∈ h_val_order.F 0 := fun r => coeff_filter_subset 0 _ (hcst r)
  obtain ⟨a, ha⟩ : ∃ a : Option (Fin s) → WittVector p (mv_poly_ring_witt_verschiebung_filtration R s m),
      ∀ o, a o = WittVector.teichmuller p (C (o.elim y ξ)) := ⟨_, fun _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Option (Fin s) → WittVector p (mv_poly_ring_witt_verschiebung_filtration R s m), ∀ o,
      h o = WittVector.mk p fun k => if k = 0 then 0 else (structure_sigma_decomposition_and_lattice.alg_ev_map j (witt_vector_from_option_witt_vector_frobenius_3 p y ξ m e o)).coeff k :=
    ⟨_, fun _ => rfl⟩
  have h_sqrt8_lambda_eta : ∀ o, structure_sigma_decomposition_and_lattice.alg_ev_map j (witt_vector_from_option_witt_vector_frobenius_3 p y ξ m e o) = a o + h o := by
    intro o
    refine WittVector.ext fun k => ?_
    rw [WittVector.coeff_add_of_disjoint k (a o) (h o) ?_]
    · rcases k with _ | k
      · simp [ha, hh, truncate_coeff, witt_vector_from_option_coeff_zero]
      · simp [ha, hh]
    · intro n
      rcases n with _ | n
      · right; simp [hh]
      · left; simp [ha]
  have spectrum_map_comp : ∀ o : Option (Fin s), C (o.elim y ξ) ∈ Ψ.F ((1 : ℕ) : ℤ) := by
    rintro (_ | i)
    · exact hC 1 y E.mem.1
    · exact hC 1 (ξ i) (E.mem.2.1 i)
  have ha₁ : ∀ o, a o ∈ Ψ₁.F ((1 : ℕ) : ℤ) := fun o => by
    rw [ha]; exact coeff_filter _ _ (h_valuation_order _ _ (spectrum_map_comp o))
  have ha₀ : ∀ o, a o ∈ h_val_order.F ((1 : ℕ) : ℤ) := fun o => by
    rw [ha]; exact coeff_filter_subset _ _ (h_valuation_order _ _ (spectrum_map_comp o))
  have h_x_cubed_le : ∀ (i : Fin s) (n : ℕ) (hn : n < m), (X (i, ⟨n, hn⟩) : mv_poly_ring_witt_verschiebung_filtration R s m) ∈
      Ψ.F ((α * (n + 1) - 3 * g : ℤ) * (p : ℤ) ^ (n + 1)) := by
    intro i n hn
    have hx := hX (i, ⟨n, hn⟩)
    dsimp only at hx
    refine h_psi_prop_2 (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp _)) hx
    have : (3 * g : ℤ) ≤ (degree_weight_function_witt_verschiebung_filtration g E.i₀ i : ℤ) := by
      unfold degree_weight_function_witt_verschiebung_filtration; split_ifs <;> push_cast <;> omega
    linarith
  have hh₁ : ∀ o, h o ∈ Ψ₁.F (-((3 * g : ℕ) : ℤ)) := by
    intro o
    refine (h_next_bound _ _).2 fun k _ => ?_
    rw [hh]
    simp only [WittVector.coeff_mk]
    split_ifs with transition_matrix_existence
    · exact zero_mem _
    · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      rw [truncate_coeff]
      split_ifs with hnj
      · have hnm : n < m := by omega
        rcases o with _ | i
        · rw [witt_vector_from_option_coeff_succ_none           p y ξ e hnm]
          convert he n (by omega) using 2
          push_cast; ring
        · rw [witt_vector_from_option_coeff_succ_some           p y ξ e i hnm]
          convert h_x_cubed_le i n hnm using 2
          push_cast; ring
      · exact zero_mem _
  set c := card_le_pow_self p K (mv_poly_ring_witt_verschiebung_filtration R s m) with h_c_def
  have h_8g_le_alpha : (8 * g : ℤ) ≤ α := by exact_mod_cast hα
  have h_u_mem_2 : (1 : ℤ) ≤ g := by exact_mod_cast hg
  have hg1 : ((g - 1 : ℕ) : ℤ) = g - 1 := by omega
  have nat_cast_mul_eq : ((1 * (g - 1) : ℕ) : ℤ) = g - 1 := by omega
  have h3g : ((3 * g : ℕ) : ℤ) = 3 * g := by push_cast; ring
  have total_coeff_degree : E.P.totalDegree ≤ g - 1 := by have := E.deg; omega
  obtain ⟨-, lin_diff_eq⟩ := hT (WittVector p K) (WittVector p (mv_poly_ring_witt_verschiebung_filtration R s m)) (Option (Fin s)) c Ψ₁ 1 (3 * g)
    (g - 1) a h E.P psi_component hc₁ (fun o => ⟨ha₁ o, hh₁ o⟩) total_coeff_degree
  have h_total_degree_3 : ∀ Q : MvPolynomial (Option (Fin s)) (WittVector p K), Q.totalDegree ≤ g - 1 →
      eval₂ c a Q ∈ h_val_order.F ((g - 1 : ℕ) : ℤ) := by
    intro Q hQ
    have h1 := (hT (WittVector p K) (WittVector p (mv_poly_ring_witt_verschiebung_filtration R s m)) (Option (Fin s)) c h_val_order 1 0 (g - 1) a 0 Q
      h_valuation_6 hc₀ (fun o => ⟨ha₀ o, by simp⟩) hQ).1
    rwa [one_mul] at h1
  have hP0 : (eval₂ c a E.P).coeff 0 = 0 := by
    have h1 := witt_vector_coeff_zero_commutes p (IsScalarTower.toAlgHom K R (mv_poly_ring_witt_verschiebung_filtration R s m)) a (fun o => o.elim y ξ)
      (fun o => by rw [ha]; simp [MvPolynomial.algebraMap_eq]) E.P
    rw [E.zero, map_zero] at h1
    exact h1
  have hPa : eval₂ c a E.P ∈ Ψ₁.F (((g - 1 : ℕ) : ℤ) - α) :=
    shift _ _ (coeff_in_filter_succ _ _ (h_total_degree_3 E.P total_coeff_degree)) hP0
  obtain ⟨tt, h_norm_sq_nonneg⟩ : ∃ tt : Option (Fin s) → WittVector p (mv_poly_ring_witt_verschiebung_filtration R s m), ∀ o,
      tt o = WittVector.teichmuller p ((eval₂ c a (pderiv o E.P)).coeff 0) := ⟨_, fun _ => rfl⟩
  have h_proj_orth : ∀ o, (pderiv o E.P).totalDegree ≤ g - 1 := fun o =>
    (total_degree_pderiv_le o E.P).trans total_coeff_degree
  have h_coeff_filter : ∀ o, coeff_in_filter_scaled Ψ ((g - 1 : ℕ) : ℤ) (j + 1) (tt o) := fun o => by
    rw [h_norm_sq_nonneg]; exact h_valuation_order _ _ (by simpa using coeff_in_filter_succ _ _ (h_total_degree_3 _ (h_proj_orth o)) 0 (Nat.zero_le _))
  have hd : ∀ o, eval₂ c a (pderiv o E.P) - tt o ∈ Ψ₁.F (((g - 1 : ℕ) : ℤ) - α) := by
    intro o
    refine shift _ _ (coeff_in_filter_succ _ _ (sub_mem (h_total_degree_3 _ (h_proj_orth o)) (coeff_filter_subset _ _ (h_coeff_filter o)))) ?_
    show WittVector.constantCoeff (p := p) (eval₂ c a (pderiv o E.P) - tt o) = 0
    rw [map_sub, h_norm_sq_nonneg]
    exact sub_eq_zero.2 rfl
  obtain ⟨span_power, hp1, hp2, hp3, nonneg_eight_m0⟩ : ∃ span_power : Bool × Option (Option (Fin s)) → WittVector p (mv_poly_ring_witt_verschiebung_filtration R s m),
      span_power (false, none) = eval₂ c a E.P ∧
      span_power (true, none) = eval₂ c (a + h) E.P - eval₂ c a E.P - ∑ o, eval₂ c a (pderiv o E.P) * h o ∧
      (∀ o, span_power (false, some o) = tt o * h o) ∧
      (∀ o, span_power (true, some o) = (eval₂ c a (pderiv o E.P) - tt o) * h o) :=
    ⟨fun x => Option.elim x.2
      (cond x.1 (eval₂ c (a + h) E.P - eval₂ c a E.P - ∑ o, eval₂ c a (pderiv o E.P) * h o)
        (eval₂ c a E.P))
      (fun o => cond x.1 ((eval₂ c a (pderiv o E.P) - tt o) * h o) (tt o * h o)),
      rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  have hsum : eval₂ c (a + h) E.P = ∑ x, span_power x := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option (fun ideal_O_mul_vec_closed => span_power (true, ideal_O_mul_vec_closed)),
      Fintype.sum_option (fun ideal_O_mul_vec_closed => span_power (false, ideal_O_mul_vec_closed)), hp1, hp2]
    simp only [hp3, nonneg_eight_m0]
    have e1 : ∑ o, eval₂ c a (pderiv o E.P) * h o =
        ∑ o, tt o * h o + ∑ o, (eval₂ c a (pderiv o E.P) - tt o) * h o := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun o _ => by ring
    linear_combination e1
  have hball : ∀ x ∈ (Finset.univ : Finset (Bool × Option (Option (Fin s)))),
      witt_coefficient_filter_condition p Ψ α (-(2 * g : ℤ)) (j + 1) (span_power x) := by
    rintro ⟨_ | _, _ | o⟩ _
    · rw [hp1]; exact (h_next_bound _ _).1 (psi_component (by linarith) hPa)
    · rw [hp3]
      exact (h_next_bound _ _).1 (psi_component (by linarith) (Ψ₁.mul (coeff_filter _ _ (h_coeff_filter o)) (hh₁ o)))
    · rw [hp2]; exact (h_next_bound _ _).1 (psi_component (by linarith) lin_diff_eq)
    · rw [nonneg_eight_m0]; exact (h_next_bound _ _).1 (psi_component (by linarith) (Ψ₁.mul (hd o) (hh₁ o)))
  have h_apply_2 := h_derivation_rule (-(2 * g : ℤ)) _ Finset.univ span_power hball (j + 1) (by omega) le_rfl
  have tag_of : ∀ (γ : ℤ) w, w ∈ Ψ₁.F γ → γ ≤ -(4 * g : ℤ) - 1 →
      w.coeff (j + 1) ∈ Ψ.F ((α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1)) := by
    intro γ w hw hγ
    refine h_psi_prop_2 (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp _)) ((h_next_bound γ w).1 hw (j + 1) le_rfl)
    push_cast; linarith
  have h_deg : ∀ x, (span_power x).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1)) := by
    rintro ⟨_ | _, _ | o⟩
    · rw [hp1]; exact tag_of _ _ hPa (by linarith)
    · rw [hp3, h_norm_sq_nonneg, valuation_weight_filtration.teichmuller_times_witt_coeff]
      simp [hh, truncate_coeff]
    · rw [hp2]; exact tag_of _ _ lin_diff_eq (by linarith)
    · rw [nonneg_eight_m0]; exact tag_of _ _ (Ψ₁.mul (hd o) (hh₁ o)) (by linarith)
  have hle : ((-(2 * g : ℤ)) - α + α * ((j + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (j + 1) ≤
      (α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1) :=
    mul_le_mul_of_nonneg_right (by push_cast; linarith) (pow_nonneg hp _)
  have height_sum_bound_4 : (∑ x, span_power x).coeff (j + 1) - ∑ x, (span_power x).coeff (j + 1) + ∑ x, (span_power x).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1)) :=
    add_mem (h_psi_prop_2 hle h_apply_2) (sum_mem fun x _ => h_deg x)
  rw [sub_add_cancel] at height_sum_bound_4
  show (eval₂ c (fun o => structure_sigma_decomposition_and_lattice.alg_ev_map j (witt_vector_from_option_witt_vector_frobenius_3 p y ξ m e o)) E.P).coeff (j + 1) ∈ _
  rw [show (fun o => structure_sigma_decomposition_and_lattice.alg_ev_map j (witt_vector_from_option_witt_vector_frobenius_3 p y ξ m e o)) = a + h from funext h_sqrt8_lambda_eta, hsum]
  exact height_sum_bound_4

theorem frobenius_scaled_coefficient_bound (hW : witt_filtration_transfer_statement p) (hT : multivariate_polynomial_filtration_bound) [CharP R p] (E : implicit_function_data_witt_verschiebung_filtration p K Φ g y ξ)
    (hg : 0 < g) {α : ℕ} (hα : 8 * g ≤ α) {m : ℕ} (Ψ : step_function_structure_entropy_decomposition_determinant (mv_poly_ring_witt_verschiebung_filtration R s m)) (h_psi_prop_2 : Monotone Ψ.F)
    (hC : ∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D)
    (hX : ∀ v : Fin s × Fin m, X v ∈
      Ψ.F ((α * ((v.2 : ℕ) + 1) - degree_weight_function_witt_verschiebung_filtration g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    (j : ℕ) (hj : j < m) :
    C (E.M' ^ p ^ (j + 1)) * frobenius_sequence p E m j ∈
      Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  have hp : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
  have hc0 : ∀ r, ((algebraMap K R).comp (WittVector.constantCoeff (p := p) (R := K))) r ∈ Φ.F 0 := by
    intro r
    rw [RingHom.comp_apply, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ Φ.one
  have existence_special_eigenvector : ∀ o : Option (Fin s), o.elim y ξ ∈ Φ.F 1 := by
    rintro (_ | i)
    exacts [E.mem.1, E.mem.2.1 i]
  have total_coeff_degree : E.P.totalDegree ≤ g - 1 := by have := E.deg; omega
  have h_divides_2 : ∀ o, eval_constant_coeff p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv o E.P) ∈ Φ.F (g - 1) :=
    fun o => eval2_preserves_filtration Φ _ hc0 _ existence_special_eigenvector ((total_degree_pderiv_le o E.P).trans total_coeff_degree)
  have hg' : 1 + (g - 1) = g := by omega
  have hM : E.M ∈ Φ.F g := by
    have := Φ.mul E.mem.2.2.1 (h_divides_2 (some E.i₀))
    rw [hg'] at this
    exact neg_mem this
  have m_le_m_sq : E.M * E.M' = 1 := by
    simp only [implicit_function_data_witt_verschiebung_filtration.M, implicit_function_data_witt_verschiebung_filtration.M']
    linear_combination
      (E.u' * eval_constant_coeff p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some E.i₀) E.P)) * E.hu + E.hu'
  have he : ∀ k < j, frobenius_sequence p E m k ∈ Ψ.F ((α * (k + 1) - 3 * g : ℤ) * (p : ℤ) ^ (k + 1)) := by
    intro k hk
    have h3 := Ψ.mul (hC _ _ (alg_valuation_pow Φ hM (p ^ (k + 1)))) (ih k hk (by omega))
    rw [← mul_assoc, ← map_mul, ← mul_pow, m_le_m_sq, one_pow, map_one, one_mul] at h3
    refine h_psi_prop_2 (le_of_eq ?_) h3
    push_cast; ring
  have hr := eval_coefficient_filter_bound p hW hT E hα hg Ψ h_psi_prop_2 hC hX (frobenius_sequence p E m) hj he
  have v_le_bound_expr : E.M' ^ p ^ (j + 1) * E.u ^ p ^ (j + 1) = (-E.u') ^ p ^ (j + 1) := by
    rw [← mul_pow]
    congr 1
    simp only [implicit_function_data_witt_verschiebung_filtration.M']
    linear_combination (-E.u') * E.hu
  rw [frobenius_sequence_fixed_point, frobenius_correction_term, ← mul_assoc, mul_neg, ← map_mul, v_le_bound_expr,
    mul_add (-C ((-E.u') ^ p ^ (j + 1))), Finset.mul_sum]
  refine add_mem (sum_mem fun i _ => ?_) ?_
  · rw [witt_vector_from_option_coeff_succ_some p y ξ _ i hj, neg_mul, ← mul_assoc, ← map_mul, ← mul_pow]
    refine neg_mem ?_
    have hx := hX (i, ⟨j, hj⟩)
    dsimp only at hx
    by_cases hi : i = E.i₀
    · have h1 : -E.u' * eval_constant_coeff p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i) E.P) = -1 := by
        rw [hi, neg_mul, E.hu']
      rw [h1]
      have h_r_le_r_pow4 : degree_weight_function_witt_verschiebung_filtration g E.i₀ i = 4 * g := by simp [degree_weight_function_witt_verschiebung_filtration, hi]
      rw [h_r_le_r_pow4] at hx
      refine h_psi_prop_2 (le_of_eq ?_) (Ψ.mul (hC _ _ (alg_valuation_pow Φ (neg_mem Φ.one) (p ^ (j + 1)))) hx)
      push_cast; ring
    · have h1 : -E.u' * eval_constant_coeff p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i) E.P) ∈ Φ.F g := by
        have := Φ.mul (neg_mem E.mem.2.2.2) (h_divides_2 (some i))
        rwa [hg'] at this
      have h_degree_eq_2 : degree_weight_function_witt_verschiebung_filtration g E.i₀ i = 8 * g := by simp [degree_weight_function_witt_verschiebung_filtration, hi]
      rw [h_degree_eq_2] at hx
      refine h_psi_prop_2 ?_ (Ψ.mul (hC _ _ (alg_valuation_pow Φ h1 (p ^ (j + 1)))) hx)
      push_cast
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ g by positivity) (pow_nonneg hp (j + 1))]
  · rw [neg_mul]
    refine neg_mem (h_psi_prop_2 (le_of_eq ?_)
      (Ψ.mul (hC _ _ (alg_valuation_pow Φ (neg_mem E.mem.2.2.2) (p ^ (j + 1)))) hr))
    push_cast; ring

theorem witt_vector_frobenius_evaluation [CharP K p] (hL : coeff_recursion_formula p) (E : implicit_function_data_witt_verschiebung_filtration p K Φ g y ξ) {m : ℕ} {A : Type}
    [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A) (x : Fin s → WittVector p A)
    (hY : Y.coeff 0 = f y) (hx : ∀ i, (x i).coeff 0 = f (ξ i))
    (hrel : ∀ j ≤ m, (eval_witt_poly p K (fun o : Option (Fin s) => o.elim Y x) E.P).coeff j = 0)
    (j : ℕ) (hj : j < m) :
    Y.coeff (j + 1) = eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) (frobenius_sequence p E m j) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  obtain ⟨φ, hφ⟩ : ∃ φ : mv_poly_ring_witt_verschiebung_filtration R s m →+* A,
      φ = eval₂Hom f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) := ⟨_, rfl⟩
  have phi_decomposition : ∀ Q, eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) Q = φ Q := by
    intro Q; rw [hφ, coe_eval₂Hom]
  have phi_eq_f : ∀ r, φ (C r) = f r := fun r => by rw [← phi_decomposition, eval₂_C]; rfl
  have h_phi_coeff_eq : ∀ v, φ (X v) = (x v.1).coeff ((v.2 : ℕ) + 1) := fun v => by rw [← phi_decomposition, eval₂_X]
  have is_unit_preserved_under_ring_map : ∀ w : WittVector p K, WittVector.map φ (card_le_pow_self p K (mv_poly_ring_witt_verschiebung_filtration R s m) w) = card_le_pow_self p K A w := by
    intro w; refine WittVector.ext fun n => ?_
    rw [card_le_pow_self, card_le_pow_self, WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff,
      MvPolynomial.algebraMap_apply, phi_eq_f, AlgHom.commutes]
  have corollary_Q : ∀ o : Option (Fin s), (o.elim Y x).coeff 0 = f (o.elim y ξ) := by
    rintro (_ | i)
    exacts [hY, hx i]
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  have h_log_height_bound_16 : ∀ o, structure_sigma_decomposition_and_lattice.alg_ev_map j (o.elim Y x) =
      WittVector.map φ (structure_sigma_decomposition_and_lattice.alg_ev_map j (witt_vector_from_option_witt_vector_frobenius_3 p y ξ m (frobenius_sequence p E m) o)) := by
    intro o; refine WittVector.ext fun n => ?_
    rw [WittVector.map_coeff, truncate_coeff, truncate_coeff]
    split_ifs with hn
    · rcases n with _ | n
      · rw [witt_vector_from_option_coeff_zero, phi_eq_f, corollary_Q]
      · have hnm : n < m := by omega
        rcases o with _ | i
        · rw [witt_vector_from_option_coeff_succ_none           p y ξ _ hnm, ← phi_decomposition]
          exact ih n (by omega) hnm
        · rw [witt_vector_from_option_coeff_succ_some           p y ξ _ i hnm, h_phi_coeff_eq]
          rfl
    · rw [map_zero]
  have h_linear_map_3 := hL (WittVector p K) A (Option (Fin s)) (card_le_pow_self p K A) (fun o => o.elim Y x) E.P j
  beta_reduce at h_linear_map_3
  rw [show (eval₂ (card_le_pow_self p K A) (fun o => o.elim Y x) E.P).coeff (j + 1) = 0 from hrel (j + 1) hj] at h_linear_map_3
  have pred_trace : eval₂ (card_le_pow_self p K A) (fun o => structure_sigma_decomposition_and_lattice.alg_ev_map j (o.elim Y x)) E.P = WittVector.map φ
      (eval₂ (card_le_pow_self p K (mv_poly_ring_witt_verschiebung_filtration R s m)) (fun o => structure_sigma_decomposition_and_lattice.alg_ev_map j (witt_vector_from_option_witt_vector_frobenius_3 p y ξ m (frobenius_sequence p E m) o)) E.P) := by
    rw [eval₂_comp_left]
    congr 1
    · exact (RingHom.ext is_unit_preserved_under_ring_map).symm
    · funext o; exact h_log_height_bound_16 o
  have h_pos_zero_two : ∀ o, (eval₂ (card_le_pow_self p K A) (fun o => o.elim Y x) (pderiv o E.P)).coeff 0 =
      f (eval_constant_coeff p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv o E.P)) := fun o =>
    witt_vector_coeff_zero_commutes p f _ _ corollary_Q _
  rw [pred_trace, WittVector.map_coeff, Fintype.sum_option] at h_linear_map_3
  simp only [h_pos_zero_two, Option.elim_none, Option.elim_some] at h_linear_map_3
  have hq : (f E.u * f (eval_constant_coeff p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv none E.P))) ^
      p ^ (j + 1) = 1 := by
    rw [← map_mul, E.hu, map_one, one_pow]
  rw [frobenius_sequence_fixed_point, frobenius_correction_term, phi_decomposition]
  unfold eval_witt_poly
  simp only [map_mul, map_neg, map_add, map_sum, map_pow, phi_eq_f]
  simp only [witt_vector_from_option_coeff_succ_some p y ξ _ _ hj, h_phi_coeff_eq]
  linear_combination (-(f E.u) ^ p ^ (j + 1)) * h_linear_map_3 + (-Y.coeff (j + 1)) * hq

end Witt

end witt_vector_frobenius

open MvPolynomial witt_vector_frobenius in
theorem char_p_field_has_witt_vectors : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], witt_vector_filtration p K := by
  intro p _ K _ _ hW hT hL hC s g H m R _ _ Φ y ξ E hg
  refine ⟨fun j => frobenius_sequence p E m j, fun α hα j => ?_, fun A _ _ f Y x hY hx hrel j =>
    witt_vector_frobenius_evaluation p hL E f Y x hY hx hrel j j.2⟩
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro b
    refine ⟨fun _ => Subsingleton.elim _ _, ?_⟩
    convert zero_mem (Φ.F _) using 2
  have : CharP R p := charP_of_injective_algebraMap (algebraMap K R).injective p
  obtain ⟨Ψ, h_psi_prop_2, hΨ, h_filter_map, psi_x_eq_phi⟩ := hC s H m g α R Φ E.i₀
  exact (hΨ _ _).1 (frobenius_scaled_coefficient_bound p hW hT E hg hα Ψ h_psi_prop_2 h_filter_map psi_x_eq_phi j j.2)

end bounded_height_framework.height_bound_implications.bounded_pole_structure
