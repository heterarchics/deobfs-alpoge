module

public import Proofs.weight_sieve_construction
public import Proofs.predicate_height_bounds
public import Proofs.mgf_diophantine_transfer
public import Proofs.modular_shift_maps
public import Proofs.sum_type_zmod_gauss
public import Proofs.product_family_lift
public import Proofs.product_reindex_identity
public import Proofs.equivariant_product_reindex
public import Proofs.free_lattice_independence
public import Proofs.approximation_transfer_2
public import Proofs.valuation_ordering_property
public import Proofs.sieving_log_bounds
public import Proofs.convex_finsum_properties

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.iterative_zeta_approximation_assembly

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.main_sieve_estimate.zmod_sum_type_constructions spectral_character_approximation.sieve_construction_estimates

open Classical

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

def sum_elim_nat_iterative_zeta_approximation_assembly (σ : Type) (q q₂ : ℕ) : σ ⊕ σ → ℕ := Sum.elim (fun _ => q₂) (fun _ => q)

instance sum_elim_nat_nezero_iterative_zeta_approximation_assembly {σ : Type} {q q₂ : ℕ} [NeZero q] [NeZero q₂] (α : σ ⊕ σ) : NeZero (sum_elim_nat_iterative_zeta_approximation_assembly σ q q₂ α) := by
  cases α <;> simp only [sum_elim_nat_iterative_zeta_approximation_assembly, Sum.elim_inl, Sum.elim_inr] <;> infer_instance

def box_product_equiv (σ : Type) (q q₂ N : ℕ) :
    (∀ k : (σ ⊕ σ) × Fin N, ZMod (sum_elim_nat_iterative_zeta_approximation_assembly σ q q₂ k.1)) ≃
      (Fin N → (Box fun _ : σ => q) × (Box fun _ : σ => q₂)) where
  toFun X i := (fun α => X (Sum.inr α, i), fun α => X (Sum.inl α, i))
  invFun Y k := match k with
    | (Sum.inl α, i) => (Y i).2 α
    | (Sum.inr α, i) => (Y i).1 α
  left_inv X := by
    funext k
    rcases k with ⟨α | α, i⟩ <;> rfl
  right_inv _ := rfl

def sum_elim_exp (σ : Type) (eq eq₂ : ℕ) : σ ⊕ σ → ℕ := Sum.elim (fun _ => eq₂) (fun _ => eq)

theorem sum_elim_pow_commute {σ : Type} (eq eq₂ : ℕ) (α : σ ⊕ σ) : sum_elim_nat_iterative_zeta_approximation_assembly σ (2 ^ eq) (2 ^ eq₂) α = 2 ^ sum_elim_exp σ eq eq₂ α := by
  cases α <;> rfl

def sum_elim_scaled_pair_sieve_parity_and_spectral_tools {σ : Type} (a : σ → grid_function_type) : σ ⊕ σ → grid_function_type :=
  Sum.elim (fun α => subtract_threshold_sieve_construction_estimates (a α) (1 / 2)) fun α => cap_at_threshold (a α) (1 / 2)

def eval_scaled_sum_elim {σ : Type} (h η : ℝ) (a : σ → grid_function_type) : σ ⊕ σ → ℕ → ℝ → ℝ≥0 := fun α => (sum_elim_scaled_pair_sieve_parity_and_spectral_tools a α).iterative_join h η

theorem eval_scaled_sum_elim_unfold {σ : Type} (h η : ℝ) (a : σ → grid_function_type) :
    eval_scaled_sum_elim h η a = Sum.elim (fun α => (subtract_threshold_sieve_construction_estimates (a α) (1 / 2)).iterative_join h η) fun α => (cap_at_threshold (a α) (1 / 2)).iterative_join h η := by
  funext α
  cases α <;> rfl

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q₂ : ℕ} [NeZero q] [NeZero q₂]

def lift_box_to_sum (N : ℕ) (y : approximation_data_field_sieve_construction w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))) :
    approximation_data_field_sieve_construction w (∀ k : (σ ⊕ σ) × Fin N, ZMod (sum_elim_nat_iterative_zeta_approximation_assembly σ q q₂ k.1)) :=
  preimage_2 (box_product_equiv σ q q₂ N) (matrix_word_data.equiv_is_valid _) (approximation_data_field_sieve_construction.iInf_mem_x fun _ : Fin N => y)

def pair_to_sum_indexed (F₁ : σ → approximation_data_field_sieve_construction w (ZMod q)) (F₂ : σ → approximation_data_field_sieve_construction w (ZMod q₂)) (N : ℕ) :
    ∀ k : (σ ⊕ σ) × Fin N, approximation_data_field_sieve_construction w (ZMod (sum_elim_nat_iterative_zeta_approximation_assembly σ q q₂ k.1))
  | (Sum.inl α, _) => F₂ α
  | (Sum.inr α, _) => F₁ α

def box_to_int (σ : Type) (q₃ N : ℕ) : (Box fun _ : σ × Fin N => q₃) → σ × Fin N → ℤ :=
  fun d k => ((d k).val : ℤ)

theorem sqrt_sum_const (N : ℕ) {e : ℝ} (he : 0 ≤ e) : Real.sqrt (∑ _i : Fin N, e ^ 2) = Real.sqrt N * e := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq he]

def pi_prod_distrib {N : ℕ} (Γ Δ : Fin N → Type) : ((∀ i, Γ i) × ∀ i, Δ i) ≃ ∀ i, Γ i × Δ i where
  toFun p i := (p.1 i, p.2 i)
  invFun z := (fun i => (z i).1, fun i => (z i).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem dist_pi_scaled {N : ℕ} {Γ : Fin N → Type} [∀ i, Fintype (Γ i)] {F F' : ∀ i, approximation_data_field_sieve_construction w (Γ i)} {e : ℝ}
    (h : ∀ i, corner_distance_structure (F i) (F' i) e) : corner_distance_structure (approximation_data_field_sieve_construction.iInf_mem_x F) (approximation_data_field_sieve_construction.iInf_mem_x F') (Real.sqrt N * e) := by
  intro X hX
  have h2 := corner_distance_structure.iInf_mem_x h X hX
  by_cases he : 0 ≤ e
  · exact h2.trans_eq (sqrt_sum_const N he)
  · rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      simpa using h2
    · exfalso
      have hi := ((indep_pi_iff (E := fun i o => X o i)).mp hX).1 ⟨0, hN⟩
      have h3 := h ⟨0, hN⟩ _ hi
      exact he (le_trans dist_nonneg h3)

theorem le_pi_scaled {N : ℕ} {Γ Δ : Fin N → Type} [∀ i, Fintype (Γ i)] [∀ i, Fintype (Δ i)]
    {act : ∀ i, Γ i → Δ i → Γ i} {F : ∀ i, approximation_data_field_sieve_construction w (Γ i)} {G : ∀ i, approximation_data_field_sieve_construction w (Δ i)} {d c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, Le (act i) (F i) (G i) (d * Real.sqrt c)) :
    Le (fun a x i => act i (a i) (x i)) (approximation_data_field_sieve_construction.iInf_mem_x F) (approximation_data_field_sieve_construction.iInf_mem_x G) (d * Real.sqrt (c * N)) := by
  have hp := le_pi_root_sum_square (act := act) h
  refine ⟨hp.1, fun A X h_mul_le_16 => ?_⟩
  have h2 := hp.2 A X h_mul_le_16
  by_cases h0 : 0 ≤ d * Real.sqrt c
  · refine h2.trans_eq ?_
    rw [sqrt_sum_const N h0, Real.sqrt_mul hc]
    ring
  · rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      simpa using h2
    · exfalso
      have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable fun o i => (A o i, X o i) :=
        matrix_word_data.composition_preserves_property_predicate_height_bounds (matrix_word_data.equiv_is_valid (pi_prod_distrib Γ Δ)) _ h_mul_le_16
      have hi := ((indep_pi_iff (E := fun i o => (A o i, X o i))).mp one_point_weighted_sum_probabilistic_independence_bounds).1 ⟨0, hN⟩
      have h3 := (h ⟨0, hN⟩).2 (fun o => A o ⟨0, hN⟩) (fun o => X o ⟨0, hN⟩) hi
      exact h0 (le_trans dist_nonneg h3)

theorem bijective_action_gives_surjection {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    (hb : ∀ d, Function.Bijective fun a => act a d) : uniform_fiber_cardinality fun p : Γ × Δ => act p.1 p.2 := by
  intro c
  let e : {p : Γ × Δ // act p.1 p.2 = c} ≃ Δ :=
    { toFun := fun p => p.1.2
      invFun := fun d => ⟨((Equiv.ofBijective _ (hb d)).symm c, d),
        (Equiv.ofBijective _ (hb d)).apply_symm_apply c⟩
      left_inv := by
        rintro ⟨⟨a, d⟩, hp⟩
        refine Subtype.ext (Prod.ext ?_ rfl)
        exact (Equiv.symm_apply_eq _).2 hp.symm
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem le_congruence_iterative_zeta_approximation_assembly {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ index_map_x : approximation_data_field_sieve_construction w Γ}
    {y y' : approximation_data_field_sieve_construction w Δ} {δ : ℝ} (h : Le act ξ y δ) (hξ : ∀ X, uniform_random_variable X → index_map_x.Y X = ξ.Y X)
    (hy : ∀ X, uniform_random_variable X → y'.Y X = y.Y X) : Le act index_map_x y' δ := by
  refine ⟨h.1, fun A X h_mul_le_16 => ?_⟩
  have hA : uniform_random_variable A := matrix_word_data.composition_preserves_property_predicate_height_bounds matrix_word_data.prod_fst_is_valid _ h_mul_le_16
  have hX : uniform_random_variable X := matrix_word_data.composition_preserves_property_predicate_height_bounds matrix_word_data.prod_snd_is_valid _ h_mul_le_16
  have hB : uniform_random_variable fun o => act (A o) (X o) := matrix_word_data.composition_preserves_property_predicate_height_bounds (bijective_action_gives_surjection h.1) _ h_mul_le_16
  rw [hξ A hA, hξ _ hB, hy X hX]
  exact h.2 A X h_mul_le_16

theorem le_action_congruence {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act act' : Γ → Δ → Γ} {ξ : approximation_data_field_sieve_construction w Γ}
    {y : approximation_data_field_sieve_construction w Δ} {δ : ℝ} (h : Le act ξ y δ) (hact : ∀ a d, act a d = act' a d) : Le act' ξ y δ := by
  have q_exists : act = act' := funext fun a => funext fun d => hact a d
  subst q_exists
  exact h

def swap_finsupp_equiv (σ : Type) (N : ℕ) : Fin N × (σ ⊕ σ) ≃ (σ ⊕ σ) × Fin N where
  toFun p := (p.2.swap, p.1)
  invFun k := (k.2, k.1.swap)
  left_inv p := by
    rcases p with ⟨i, s⟩
    simp
  right_inv k := by
    rcases k with ⟨s, i⟩
    simp

def reindex_via_swap_fin_sum {N : ℕ} {Γ : (σ ⊕ σ) × Fin N → Type} : (∀ k, Γ k) ≃ ∀ p, Γ (swap_finsupp_equiv σ N p) where
  toFun X p := X (swap_finsupp_equiv σ N p)
  invFun Y k := match k with
    | (Sum.inl α, i) => Y (i, Sum.inr α)
    | (Sum.inr α, i) => Y (i, Sum.inl α)
  left_inv X := by
    funext k
    rcases k with ⟨α | α, i⟩ <;> rfl
  right_inv Y := by
    funext p
    rcases p with ⟨i, α | α⟩ <;> rfl

def reindex_curried_swap {N : ℕ} {Γ : (σ ⊕ σ) × Fin N → Type} : (∀ k, Γ k) ≃ ∀ (i : Fin N) (s : σ ⊕ σ), Γ (s.swap, i) where
  toFun X i s := X (s.swap, i)
  invFun Y k := match k with
    | (Sum.inl α, i) => Y i (Sum.inr α)
    | (Sum.inr α, i) => Y i (Sum.inl α)
  left_inv X := by
    funext k
    rcases k with ⟨α | α, i⟩ <;> rfl
  right_inv Y := by
    funext i s
    cases s <;> rfl

theorem product_measure_swap_decomposition {N : ℕ} {Γ : (σ ⊕ σ) × Fin N → Type} [∀ k, Fintype (Γ k)] (G : ∀ k, approximation_data_field_sieve_construction w (Γ k))
    (X : product_finite_type → ∀ k, Γ k) (hX : uniform_random_variable X) :
    (approximation_data_field_sieve_construction.iInf_mem_x G).Y X = (approximation_data_field_sieve_construction.iInf_mem_x fun i : Fin N => approximation_data_field_sieve_construction.iInf_mem_x fun s : σ ⊕ σ => G (s.swap, i)).Y
      fun o i s => X o (s.swap, i) := by
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable fun o p => X o (swap_finsupp_equiv σ N p) :=
    matrix_word_data.composition_preserves_property_predicate_height_bounds (matrix_word_data.equiv_is_valid (reindex_via_swap_fin_sum (Γ := Γ))) X hX
  rw [spectral_character_approximation.main_sieve_estimate.bounded_index_compression.pi_congr_equiv_invariance (swap_finsupp_equiv σ N) G X hX]
  exact spectral_character_approximation.main_sieve_estimate.bounded_index_compression.product_index_reindexing (fun p => G (swap_finsupp_equiv σ N p)) _ one_point_weighted_sum_probabilistic_independence_bounds

def prod_comm_equiv {N : ℕ} {Γ : σ × Fin N → Type} : (∀ k, Γ k) ≃ ∀ p, Γ (Equiv.prodComm (Fin N) σ p) where
  toFun X p := X (Equiv.prodComm (Fin N) σ p)
  invFun Y k := Y (k.2, k.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem product_measure_comm_decomposition {N : ℕ} {Γ : σ × Fin N → Type} [∀ k, Fintype (Γ k)] (G : ∀ k, approximation_data_field_sieve_construction w (Γ k))
    (X : product_finite_type → ∀ k, Γ k) (hX : uniform_random_variable X) :
    (approximation_data_field_sieve_construction.iInf_mem_x G).Y X = (approximation_data_field_sieve_construction.iInf_mem_x fun i : Fin N => approximation_data_field_sieve_construction.iInf_mem_x fun α : σ => G (α, i)).Y fun o i α => X o (α, i) := by
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable fun o p => X o (Equiv.prodComm (Fin N) σ p) :=
    matrix_word_data.composition_preserves_property_predicate_height_bounds (matrix_word_data.equiv_is_valid (prod_comm_equiv (Γ := Γ))) X hX
  rw [spectral_character_approximation.main_sieve_estimate.bounded_index_compression.pi_congr_equiv_invariance (Equiv.prodComm (Fin N) σ) G X hX]
  exact spectral_character_approximation.main_sieve_estimate.bounded_index_compression.product_index_reindexing (fun p => G (Equiv.prodComm (Fin N) σ p)) _ one_point_weighted_sum_probabilistic_independence_bounds

def zmod_sum_pi_reindex (σ : Type) (q q₂ N : ℕ) :
    (∀ k : (σ ⊕ σ) × Fin N, ZMod (sum_elim_nat_iterative_zeta_approximation_assembly σ q q₂ k.1)) ≃
      (Fin N → ∀ s : σ ⊕ σ, ZMod (Sum.elim (fun _ : σ => q) (fun _ : σ => q₂) s)) where
  toFun X i s := match s with
    | Sum.inl α => X (Sum.inr α, i)
    | Sum.inr α => X (Sum.inl α, i)
  invFun Y k := match k with
    | (Sum.inl α, i) => Y i (Sum.inr α)
    | (Sum.inr α, i) => Y i (Sum.inl α)
  left_inv X := by
    funext k
    rcases k with ⟨α | α, i⟩ <;> rfl
  right_inv Y := by
    funext i s
    cases s <;> rfl

def box_prod_comm_equiv (σ : Type) (q₃ N : ℕ) : (Box fun _ : σ × Fin N => q₃) ≃ (Fin N → Box fun _ : σ => q₃) where
  toFun d i α := d (α, i)
  invFun e k := e k.2 k.1
  left_inv _ := rfl
  right_inv _ := rfl

def scale_family_swap {sc : sieve_parameter_context} {p₁ p₂ : σ → ℕ → ℝ → ℝ≥0} {N : ℕ} {Q : (σ ⊕ σ) × Fin N → ℕ} [∀ k, NeZero (Q k)]
    (J : ∀ k : (σ ⊕ σ) × Fin N, w.field_sieve_data sc (Q k) (Sum.elim p₂ p₁ k.1)) (i : Fin N) :
    ∀ s : σ ⊕ σ, w.field_sieve_data sc (Q (s.swap, i)) (Sum.elim p₁ p₂ s)
  | Sum.inl α => J (Sum.inr α, i)
  | Sum.inr α => J (Sum.inl α, i)

theorem block_transform_bound {S S₁ radius_val : ℝ} (hr : parameter_constraints_predicate_height_bounds S S₁ radius_val) {y : approximation_data_field_sieve_construction w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))}
    {R D o ν : ℝ} {N : ℕ} (hR : R ≤ S₁) (hN₁ : (N : ℝ) ≤ S₁) (hD : N * D ≤ S / 10 ^ 9) (h : shift_invariance_bounds y R D o)
    (hν : y_common_value y ≤ ν) (hN : R ^ 2 ≤ N) (h1 : 1 ≤ ν + o) :
    shift_invariance_bounds (lift_box_to_sum N y) (10 * Real.sqrt N * (ν + o + 1) * Real.log S₁) (N * D + S₁ ^ 5 * Real.log S)
      (Real.sqrt N * o + 1 / S₁) :=
  predicate_preserved_under_map _ (diophantine_approximation_transfer_predicate_height_bounds hr hR hN₁ hD h hν hN h1)

theorem block_transform_iterative_zeta_approximation_assembly_2 {y : approximation_data_field_sieve_construction w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))} {S Λ e : ℝ} (N : ℕ)
    (h : valuation_ordering_property y S Λ e) : valuation_ordering_property (lift_box_to_sum N y) S (N * Λ) (N * e) := by
  exact pullback_predicate_height_bounds _ (spectral_character_approximation.main_sieve_estimate.main_approximation_error_bound.product_family_property_lift fun _ => h)

theorem reindexed_decoding_error_bound {y : approximation_data_field_sieve_construction w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))} (F₁ : σ → approximation_data_field_sieve_construction w (ZMod q))
    (F₂ : σ → approximation_data_field_sieve_construction w (ZMod q₂)) {e : ℝ} (N : ℕ) (h : corner_distance_structure y (approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.iInf_mem_x F₁) (approximation_data_field_sieve_construction.iInf_mem_x F₂)) e) :
    corner_distance_structure (lift_box_to_sum N y) (approximation_data_field_sieve_construction.iInf_mem_x (pair_to_sum_indexed F₁ F₂ N)) (Real.sqrt N * e) := by
  intro X hX
  have h2 := corner_distance_structure.preimage_2 (matrix_word_data.equiv_is_valid (box_product_equiv σ q q₂ N)) (dist_pi_scaled fun _ : Fin N => h) X hX
  have key : (preimage_2 (box_product_equiv σ q q₂ N) (matrix_word_data.equiv_is_valid _)
      (approximation_data_field_sieve_construction.iInf_mem_x fun _ : Fin N => approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.iInf_mem_x F₁) (approximation_data_field_sieve_construction.iInf_mem_x F₂))).Y X = (approximation_data_field_sieve_construction.iInf_mem_x (pair_to_sum_indexed F₁ F₂ N)).Y X := by
    rw [product_measure_swap_decomposition (pair_to_sum_indexed F₁ F₂ N) X hX]
    show span_of_finset_pairwise Finset.univ (fun i => (approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.iInf_mem_x F₁) (approximation_data_field_sieve_construction.iInf_mem_x F₂)).Y fun o => box_product_equiv σ q q₂ N (X o) i) =
      span_of_finset_pairwise Finset.univ (fun i => (approximation_data_field_sieve_construction.iInf_mem_x fun s : σ ⊕ σ => pair_to_sum_indexed F₁ F₂ N (s.swap, i)).Y
        fun o s => X o (s.swap, i))
    congr 1
    funext i
    have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable fun o => zmod_sum_pi_reindex σ q q₂ N (X o) i :=
      ((indep_pi_iff (E := fun i o => zmod_sum_pi_reindex σ q q₂ N (X o) i)).mp
        (matrix_word_data.composition_preserves_property_predicate_height_bounds (matrix_word_data.equiv_is_valid (zmod_sum_pi_reindex σ q q₂ N)) X hX)).1 i
    have e0 := spectral_character_approximation.product_sum_tower_bounds.sum_pi_equiv_prod_pi_zero (q := fun _ : σ => q) (q' := fun _ : σ => q₂) F₁ F₂ _ one_point_weighted_sum_probabilistic_independence_bounds
    calc (approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.iInf_mem_x F₁) (approximation_data_field_sieve_construction.iInf_mem_x F₂)).Y (fun o => box_product_equiv σ q q₂ N (X o) i)
        = (approximation_data_field_sieve_construction.iInf_mem_x fun s => Sum.rec (motive := fun s => approximation_data_field_sieve_construction w (ZMod (Sum.elim (fun _ : σ => q)
            (fun _ : σ => q₂) s))) F₁ F₂ s).Y (fun o => zmod_sum_pi_reindex σ q q₂ N (X o) i) := dist_le_zero.mp e0
      _ = _ := by
        show span_of_finset_pairwise Finset.univ _ = span_of_finset_pairwise Finset.univ _
        congr 1
        funext s
        cases s <;> rfl
  rw [← key]
  exact h2

theorem block_transform_iterative_zeta_approximation_assembly_4 {sc : sieve_parameter_context} {y : approximation_data_field_sieve_construction w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))}
    {p₁ p₂ : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ} (N : ℕ)
    (h : zmod_equidistribution_main.lwe_rounding_error_bound sc (Sum.elim p₁ p₂)
      (preimage_2 (Equiv.sumPiEquivProdPi fun s : σ ⊕ σ => ZMod (Sum.elim (fun _ : σ => q) (fun _ : σ => q₂) s))
        (probabilistic_independence_bounds.equiv_is_valid _) y) lo U δ) :
    zmod_equidistribution_main.lwe_rounding_error_bound sc (fun k : (σ ⊕ σ) × Fin N => Sum.elim p₂ p₁ k.1) (lift_box_to_sum N y) lo U δ := by
  intro Q _ hQq hlo J
  have hi := fun i : Fin N => h (fun s => Q (s.swap, i)) (fun s => by
      cases s with
      | inl α => exact hQq (Sum.inr α, i)
      | inr α => exact hQq (Sum.inl α, i))
    (fun s => hlo _) (scale_family_swap J i)
  have h2 := le_pi_scaled (Nat.cast_nonneg _) hi
  have h3 := le_map_index h2 (matrix_word_data.equiv_is_valid (zmod_sum_pi_reindex σ q q₂ N))
  have h4 := le_equiv_reindex h3 (reindex_curried_swap (Γ := fun k => ZMod (Q k)))
  have weighted_monomial_function : (fun i : Fin N => approximation_data_field_sieve_construction.iInf_mem_x fun s : σ ⊕ σ => (J (s.swap, i)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) =
      fun i => approximation_data_field_sieve_construction.iInf_mem_x fun s => (scale_family_swap J i s).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction := by
    funext i
    exact congrArg approximation_data_field_sieve_construction.iInf_mem_x (funext fun s => by cases s <;> rfl)
  have h5 := le_congruence_iterative_zeta_approximation_assembly (index_map_x := approximation_data_field_sieve_construction.iInf_mem_x fun k => (J k).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (y' := lift_box_to_sum N y) h4
    (fun A hA => by
      rw [product_measure_swap_decomposition _ A hA]
      exact congrArg (fun G : ∀ i : Fin N, approximation_data_field_sieve_construction w (∀ s : σ ⊕ σ, ZMod (Q (s.swap, i))) =>
        (approximation_data_field_sieve_construction.iInf_mem_x G).Y fun o i s => A o (s.swap, i)) weighted_monomial_function)
    (fun _ _ => rfl)
  have hcard : ((Fintype.card ((σ ⊕ σ) × Fin N) : ℕ) : ℝ) = (Fintype.card (σ ⊕ σ) : ℝ) * N := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  rw [hcard]
  refine le_action_congruence h5 fun a x => ?_
  funext k
  rcases k with ⟨α | α, i⟩ <;> rfl

theorem le_from_product_indexed_bound {sc : sieve_parameter_context} {h η : ℝ} {q₃ : ℕ} [NeZero q₃] {b : σ → grid_function_type} {c : ℝ≥0} {δ₁ : ℝ}
    {y : approximation_data_field_sieve_construction w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))}
    (hU : ∀ ζ : ∀ α, structure_with_cell_distance_bound w sc q₃ ((b α).iterative_join h η), (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) →
      Le box_pair_second_component_update y (approximation_data_field_sieve_construction.smul c (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)) (δ₁ * Real.sqrt (Fintype.card σ))) (N : ℕ) :
    ∀ ζ : ∀ k : σ × Fin N, structure_with_cell_distance_bound w sc q₃ ((b k.1).iterative_join h η), (∀ k, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ k)) →
      Le (shift_by_integer_map (extend_by_zero_to_sum (σ₀ := σ) (box_to_int σ q₃ N))) (lift_box_to_sum N y) (approximation_data_field_sieve_construction.smul c (approximation_data_field_sieve_construction.iInf_mem_x fun k => (ζ k).toapproximation_data_field_sieve_construction))
        (δ₁ * Real.sqrt (Fintype.card (σ × Fin N))) := by
  intro ζ hG
  have hi := fun i : Fin N => hU (fun α => ζ (α, i)) fun α => hG (α, i)
  have h2 := le_pi_scaled (Nat.cast_nonneg _) hi
  have h3 := le_map_index h2 (matrix_word_data.equiv_is_valid (box_prod_comm_equiv σ q₃ N))
  have h4 := le_equiv_reindex h3 (box_product_equiv σ q q₂ N)
  have h5 := le_congruence_iterative_zeta_approximation_assembly (index_map_x := lift_box_to_sum N y) (y' := approximation_data_field_sieve_construction.smul c (approximation_data_field_sieve_construction.iInf_mem_x fun k => (ζ k).toapproximation_data_field_sieve_construction)) h4
    (fun _ _ => rfl)
    (fun D hD => by
      show c • (approximation_data_field_sieve_construction.iInf_mem_x fun k => (ζ k).toapproximation_data_field_sieve_construction).Y D =
        span_of_finset_pairwise Finset.univ fun i => c • (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ (α, i)).toapproximation_data_field_sieve_construction).Y fun o => box_prod_comm_equiv σ q₃ N (D o) i
      rw [product_measure_comm_decomposition _ D hD]
      show c • span_of_finset_pairwise Finset.univ (fun i => (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ (α, i)).toapproximation_data_field_sieve_construction).Y fun o α => D o (α, i)) = _
      rw [entropy_decomposition_determinant.probabilistic_independence_bounds.convex_finset_sum_and_digit_independence.scalar_mul_sum_commutes]
      rfl)
  have hcard : ((Fintype.card (σ × Fin N) : ℕ) : ℝ) = (Fintype.card σ : ℝ) * N := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  rw [hcard]
  refine le_action_congruence h5 fun a x => ?_
  funext k
  rcases k with ⟨α | α, i⟩
  · exact congrArg (fun t => a (Sum.inl α, i) + t)
      (Int.cast_natCast (R := ZMod (sum_elim_nat_iterative_zeta_approximation_assembly σ q q₂ (Sum.inl α, i).1)) (x (α, i)).val).symm
  · exact (add_zero (a (Sum.inr α, i))).symm.trans
      (congrArg (fun t => a (Sum.inr α, i) + t) (Int.cast_zero (R := ZMod (sum_elim_nat_iterative_zeta_approximation_assembly σ q q₂ (Sum.inr α, i).1))).symm)

end spectral_character_approximation.sieve_construction_estimates.iterative_zeta_approximation_assembly

