module
public import Proofs.reversed_product_recurrence
public import Proofs.sl2_frame_sixth_power
public import Proofs.steedman_symbol_multiplicative
public import Proofs.weierstrass_isogeny_frame
public import Proofs.frame_automorphism_transfer
public import Proofs.determinant_growth_bound

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

private def iterate_galois_action_composed (s : L ≃ₐ[ℚ] L) (a : F →+* L) (n : ℕ) : F →+* L :=
  ((s ^ n : L ≃ₐ[ℚ] L) : L →+* L).comp a

omit [NumberField F] in
private lemma iterate_galois_action_zero (s : L ≃ₐ[ℚ] L) (a : F →+* L) : iterate_galois_action_composed s a 0 = a := by
  ext x; simp [iterate_galois_action_composed]

omit [NumberField F] in
private lemma iterate_galois_action_succ (s : L ≃ₐ[ℚ] L) (a : F →+* L) (n : ℕ) :
    (s : L →+* L).comp (iterate_galois_action_composed s a n) = iterate_galois_action_composed s a (n + 1) := by
  ext x; simp [iterate_galois_action_composed, pow_succ']

private lemma galois_action_periodicity_bound {d : ℕ} (hd : finrank ℚ F ≤ d) (s : L ≃ₐ[ℚ] L) (a : F →+* L) :
    ∃ m, 1 ≤ m ∧ m ≤ d ∧ iterate_galois_action_composed s a m = a := by
  have key : ∀ i j : ℕ, i < j → iterate_galois_action_composed s a i = iterate_galois_action_composed s a j → iterate_galois_action_composed s a (j - i) = a := by
    intro i j hij h
    ext x
    have hx := congrArg (fun g : F →+* L => g x) h
    simp only [iterate_galois_action_composed, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply] at hx ⊢
    rw [show j = i + (j - i) by omega, pow_add, AlgEquiv.mul_apply] at hx
    exact ((s ^ i).injective hx).symm
  have hcard : Fintype.card (F →+* L) < Fintype.card (Fin (d + 1)) := by
    rw [Fintype.card_fin, Fintype.card_eq_nat_card, Nat.card_congr (RingHom.equivRatAlgHom F L)]
    exact Nat.lt_succ_of_le ((card_algHom_le_finrank ℚ F L).trans hd)
  obtain ⟨i, j, hij, h⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (d + 1) => iterate_galois_action_composed s a i) hcard
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · exact ⟨j - i, by omega, by omega, key i j hlt h⟩
  · exact ⟨i - j, by omega, by omega, key j i hlt h.symm⟩

private lemma valuation_inequality_power {w : HeightOneSpectrum (𝓞 L)} {s : L ≃ₐ[ℚ] L}
    (hs : ∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) (n : ℕ) :
    ∀ x, w.valuation L x ≤ 1 → w.valuation L ((s ^ n) x - x) < 1 := by
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hx
    have h1 := ih x hx
    have h2 : w.valuation L ((s ^ n) x) ≤ 1 := by
      rw [show (s ^ n) x = ((s ^ n) x - x) + x by ring]
      exact Valuation.map_add_le _ h1.le hx
    rw [show (s ^ (n + 1)) x - x = (s ((s ^ n) x) - (s ^ n) x) + ((s ^ n) x - x) by
      rw [pow_succ', AlgEquiv.mul_apply]; ring]
    exact Valuation.map_add_lt _ (hs _ h2) h1

private lemma list_prod_reverse_split {M : Type*} [Monoid M] (g : ℕ → M) (n : ℕ) :
    (List.ofFn fun i : Fin (n + 1) => g (n + 1 - 1 - i)).prod =
      g n * (List.ofFn fun i : Fin n => g (n - 1 - i)).prod := by
  have h : ∀ i : Fin n, n + 1 - 1 - ((i.succ : Fin (n + 1)) : ℕ) = n - 1 - i := fun i => by
    simp only [Fin.val_succ]; omega
  rw [List.ofFn_succ, List.prod_cons]
  congr 2
  exact List.ofFn_inj.mpr (funext fun i => congrArg g (h i))

private lemma relation_one_reflexive (τ : ℍ) : perm_preserves_agreement_sets 1 τ τ := ⟨by simp, by simp⟩

private lemma det_nonzero_mod_p {X : Matrix (Fin 2) (Fin 2) ℤ} (h0 : 0 < X.det) (hlt : X.det < p) :
    (X.map ((↑) : ℤ → ZMod p)).det ≠ 0 := by
  rw [show X.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix X from rfl,
    ← RingHom.map_det, eq_intCast, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro hdvd
  have := Int.le_of_dvd h0 hdvd
  omega

theorem main_existence_theorem_mod_p {B : ℕ → ℕ} (hB : add_order_bound_j_invariant_torsion B) (f : Frame W p L) (hΔ : W.Δ ≠ 0)
    (hj : j_invariant_variant W ≠ 0) (hj' : j_invariant_variant W ≠ 1728) (preservation : cm_by_integer_multiplication W) {d : ℕ} (hd : finrank ℚ F ≤ d)
    (hp : 1000 ≤ p) (h_not_in_ball : 1000 * B (60 * d ^ 2) < p) (a b : F →+* L) {X₀ : Matrix (Fin 2) (Fin 2) ℤ}
    (h_x_nonneg : perm_preserves_agreement_sets X₀ (f.τ a) (f.τ b)) (hgen : ∀ X, perm_preserves_agreement_sets X (f.τ a) (f.τ b) → ∃ k : ℤ, X = k • X₀)
    (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L) (hw : valuation_log_at w (6 * p : L) = 0)
    (h_nilpotent : 0 ≤ valuation_log_at w (a (j_invariant_variant W))) (hs : ∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1)
    (hsab : (s : L →+* L).comp a = b) :
    ∃ m, 1 ≤ m ∧ m ≤ d ∧ is_scalar_matrix (((X₀.map ((↑) : ℤ → ZMod p)).adjugate * f.S s a) ^ (6 * m)) := by
  set e := iterate_galois_action_composed s a with he
  have e0 : e 0 = a := iterate_galois_action_zero s a
  have etale_composed_etale : ∀ n, (s : L →+* L).comp (e n) = e (n + 1) := fun n => iterate_galois_action_succ s a n
  have e1 : e 1 = b := by
    have h := etale_composed_etale 0
    rw [e0, hsab] at h
    exact h.symm
  have h_analytic_minor : ∀ i, ∀ α : ℂ, (∀ ω ∈ (period_pair_from_tau (f.τ (e i))).lattice, α * ω ∈ (period_pair_from_tau (f.τ (e i))).lattice) →
      ∃ n : ℤ, α = n := fun i _ hα => lattice_stabilizer_is_integer f hΔ preservation (e i) hα
  have h_special_eigenvector : ∀ i, ∃ X, perm_preserves_agreement_sets X (f.τ (e i)) (f.τ (e (i + 1))) := by
    intro i
    induction i with
    | zero => exact ⟨X₀, by rw [e0, zero_add, e1]; exact h_x_nonneg⟩
    | succ i ih =>
      have h := frame_automorphism_transfer f hΔ s _ _ ih
      rwa [etale_composed_etale, etale_composed_etale] at h
  choose G hG key_application using fun i => unique_minimal_matrix_relation (h_analytic_minor i) (h_special_eigenvector i)
  let Z : ℕ → Matrix (Fin 2) (Fin 2) ℤ := fun i => if i = 0 then X₀ else G i
  have morphism_evaluation_at_points : ∀ i, perm_preserves_agreement_sets (Z i) (f.τ (e i)) (f.τ (e (i + 1))) ∧
      ∀ X, perm_preserves_agreement_sets X (f.τ (e i)) (f.τ (e (i + 1))) → ∃ k : ℤ, X = k • Z i := by
    intro i
    rcases eq_or_ne i 0 with rfl | hi
    · simp only [Z, ite_true, e0, zero_add, e1]
      exact ⟨h_x_nonneg, hgen⟩
    · simp only [Z, hi, ite_false]
      exact ⟨hG i, key_application i⟩
  let Y : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) := fun i => (Z i).map ((↑) : ℤ → ZMod p)
  let T : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) := fun i => f.S s (e i)
  have hY : ∀ i, (Y i).det ≠ 0 := by
    intro i
    have hle := determinant_bound_by_growth_function hB f hΔ preservation hd (e i) (e (i + 1)) (morphism_evaluation_at_points i).1 (morphism_evaluation_at_points i).2
    refine det_nonzero_mod_p (morphism_evaluation_at_points i).1.1 ?_
    have : (B (60 * d ^ 2) : ℤ) < p := by exact_mod_cast (by omega : B (60 * d ^ 2) < p)
    omega
  have hT : ∀ i, (T i).det ≠ 0 := fun i => frame_det_nonzero f s (e i)
  have h_rel_bound_3 : ∀ i, ∃ k : ℤ, T (i + 1) * Y i = (k : ZMod p) • (Y (i + 1) * T i) := by
    intro i
    have h1 := (morphism_evaluation_at_points (i + 1)).1
    have h2 := (morphism_evaluation_at_points (i + 1)).2
    rw [← etale_composed_etale, ← etale_composed_etale] at h1 h2
    obtain ⟨k, hk⟩ := frame_matrix_scalar_relation f hΔ hj hj' hp s (e i) (e (i + 1)) (morphism_evaluation_at_points i).1 h2
    exact ⟨k, hk⟩
  choose k hk using h_rel_bound_3
  obtain ⟨m, hm1, h_half_dim, hem⟩ := galois_action_periodicity_bound hd s a
  refine ⟨m, hm1, h_half_dim, ?_⟩
  have h_derivation_rule_2 : ∀ n, perm_preserves_agreement_sets (List.ofFn fun i : Fin n => Z (n - 1 - i)).prod (f.τ (e 0)) (f.τ (e n)) := by
    intro n
    induction n with
    | zero => simpa using relation_one_reflexive (f.τ (e 0))
    | succ n ih =>
      rw [list_prod_reverse_split Z n]
      exact mobius_composition_valuation_height_bounds_5_3 ih (morphism_evaluation_at_points n).1
  have H_product_rule : is_scalar_matrix (List.ofFn fun i : Fin m => Y (m - 1 - i)).prod := by
    have hc := h_derivation_rule_2 m
    rw [show e m = e 0 from hem.trans e0.symm] at hc
    obtain ⟨c, hc⟩ := self_relation_implies_scalar_identity (h_analytic_minor 0) hc
    refine ⟨(c : ZMod p), ?_⟩
    have height_invariance_under_field_embedding : (List.ofFn fun i : Fin m => Y (m - 1 - i)).prod =
        (Int.castRingHom (ZMod p)).mapMatrix (List.ofFn fun i : Fin m => Z (m - 1 - i)).prod := by
      rw [map_list_prod, List.map_ofFn]
      rfl
    rw [height_invariance_under_field_embedding, hc, RingHom.mapMatrix_apply]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  have hS : ∀ n, 1 ≤ n → ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧
      f.S (s ^ n) a = ε • (List.ofFn fun i : Fin n => T (n - 1 - i)).prod := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact ⟨1, Or.inl rfl, by simp [T, e0]⟩
    | succ n hn ih =>
      obtain ⟨ε, hε, h_epsilon⟩ := ih
      obtain ⟨δ, hδ, h_delta_le_s⟩ := steedman_sgn_character_multiplicativity f hj hj' hp s (s ^ n) a
      refine ⟨δ * ε, ?_, ?_⟩
      · rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> simp
      · rw [pow_succ', h_delta_le_s, list_prod_reverse_split T n, h_epsilon, mul_smul_comm, smul_smul]
        rfl
  have hP : is_scalar_matrix ((List.ofFn fun i : Fin m => T (m - 1 - i)).prod ^ 6) := by
    obtain ⟨ε, hε, h_epsilon⟩ := hS m hm1
    have h_valuation_six := frame_sixth_power_is_square f hp w (s ^ m) a hem hw h_nilpotent (valuation_inequality_power hs m)
    rw [h_epsilon, smul_pow] at h_valuation_six
    rcases hε with rfl | rfl
    · simpa using h_valuation_six
    · simpa [show ((-1 : ZMod p)) ^ 6 = 1 by norm_num] using h_valuation_six
  have hrel : ∀ i, i + 1 < m → T (i + 1) * Y i = (k i : ZMod p) • (Y (i + 1) * T i) := fun i _ => hk i
  have := adjugate_power_property m T Y (fun i => (k i : ZMod p)) hT hY hrel H_product_rule hP
  simpa [Y, Z, T, e0] using this

end valuation_height_bounds_4.entropy_structure
