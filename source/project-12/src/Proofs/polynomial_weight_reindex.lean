module
public import Proofs.specialization_congruence

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_assembly
open entropy_decomposition_determinant MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.height_bound_implications.subalgebra_extension_existence
open bounded_height_framework.height_bound_implications.Core (auxiliary_structure_system_frame)

namespace system_height_transfer
variable {Φ : Type} {s m : ℕ}

def index_shift_embedding_polynomial_reindexing_weight : Φ ⊕ index_type_witt_coefficient_bounds s m → tree_node_tree_pullback_submodule (fun _ : tower_data_probabilistic_independence_bounds Φ s => m + 1)
  | .inl g => ⟨(.inl (some g), 0), Nat.succ_pos m⟩
  | .inr (.inl (o, j)) => ⟨(.inr (.inl o), j), j.2⟩
  | .inr (.inr i) => ⟨(.inr (.inr i), 0), Nat.succ_pos m⟩

def distinguished_extra_variable : tree_node_tree_pullback_submodule (fun _ : tower_data_probabilistic_independence_bounds Φ s => m + 1) := ⟨(.inl none, 0), Nat.succ_pos m⟩

def weight_power_map (p : ℕ) (v : tree_node_tree_pullback_submodule (fun _ : tower_data_probabilistic_independence_bounds Φ s => m + 1)) : ℕ := p ^ v.1.2

def reindex_polynomial_polynomial_reindexing_weight {K : Type} [CommRing K] (N : ℕ) (R : MvPolynomial (Φ ⊕ index_type_witt_coefficient_bounds s m) K) :
    computable_with_exp_bound K (fun _ : tower_data_probabilistic_independence_bounds Φ s => m + 1) :=
  ∑ b ∈ R.support, monomial (Finsupp.mapDomain index_shift_embedding_polynomial_reindexing_weight b +
    Finsupp.single distinguished_extra_variable (N - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ index_type_witt_coefficient_bounds s m → ℕ) b)) (R.coeff b)

theorem valuation_weight_formula (p : ℕ) [Fact p.Prime] (a : grid_index_type (fun _ : tower_data_probabilistic_independence_bounds Φ s => m + 1)) :
    dual_vector_sum_formula p (1 : tower_data_probabilistic_independence_bounds Φ s → ℝ) a = (Finsupp.weight (weight_power_map p) a : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [dual_vector_sum_formula, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div, weight_power_map, monomial_weight, Pi.one_apply,
    one_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ]
  field_simp

theorem weight_power_map_on_embedding (p : ℕ) (x : Φ ⊕ index_type_witt_coefficient_bounds s m) :
    weight_power_map p (index_shift_embedding_polynomial_reindexing_weight x) = (Sum.elim 1 (index_to_nat_witt_coefficient_bounds p) : Φ ⊕ index_type_witt_coefficient_bounds s m → ℕ) x := by
  rcases x with g | ⟨o, j⟩ | i <;> simp [weight_power_map, index_shift_embedding_polynomial_reindexing_weight, index_to_nat_witt_coefficient_bounds]

theorem weight_additive_decomposition (p : ℕ) (b : Φ ⊕ index_type_witt_coefficient_bounds s m →₀ ℕ) :
    Finsupp.weight (Sum.elim 1 (index_to_nat_witt_coefficient_bounds p) : Φ ⊕ index_type_witt_coefficient_bounds s m → ℕ) b =
      Finsupp.weight (Sum.elim 1 0 : Φ ⊕ index_type_witt_coefficient_bounds s m → ℕ) b +
        Finsupp.weight (Sum.elim 0 (index_to_nat_witt_coefficient_bounds p) : Φ ⊕ index_type_witt_coefficient_bounds s m → ℕ) b := by
  simp only [Finsupp.weight_apply]
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun x _ => ?_
  rcases x with g | x <;> simp

theorem weight_of_mapped_plus_single (p : ℕ) (b : Φ ⊕ index_type_witt_coefficient_bounds s m →₀ ℕ) (n : ℕ) :
    Finsupp.weight (weight_power_map p) (Finsupp.mapDomain index_shift_embedding_polynomial_reindexing_weight b + Finsupp.single distinguished_extra_variable n) =
      Finsupp.weight (Sum.elim 1 (index_to_nat_witt_coefficient_bounds p) : Φ ⊕ index_type_witt_coefficient_bounds s m → ℕ) b + n := by
  rw [map_add, Finsupp.weight_single, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (h := fun i c => c • weight_power_map p i) (fun _ => zero_smul ℕ _)
      (fun _ _ _ => add_smul _ _ _)]
  simp only [weight_power_map_on_embedding]
  simp [weight_power_map, distinguished_extra_variable]

theorem reindexed_poly_in_ideal (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] (D k : ℕ)
    (R : MvPolynomial (Φ ⊕ index_type_witt_coefficient_bounds s m) K) (hD : valuation_weight_filtration.mv_polynomial_weight_bounded (Sum.elim 1 0) (D * p ^ m) R)
    (hk : valuation_weight_filtration.mv_polynomial_weight_bounded (Sum.elim 0 (index_to_nat_witt_coefficient_bounds p)) (k * p ^ m) R) :
    reindex_polynomial_polynomial_reindexing_weight (D * p ^ m) R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : tower_data_probabilistic_independence_bounds Φ s => m + 1) K 1 (D + k : ℕ) := by
  refine Submodule.sum_mem _ fun b hb => ?_
  rw [weight_le_submodule_graded_ideal_witt_constructions_2, mem_restrictSupport_iff]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 ha)), Set.mem_setOf_eq, valuation_weight_formula,
    weight_of_mapped_plus_single, weight_additive_decomposition]
  have h1 := hD b hb
  have h2 := hk b hb
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [div_le_iff₀ hp]
  have : Finsupp.weight (Sum.elim 1 0 : Φ ⊕ index_type_witt_coefficient_bounds s m → ℕ) b +
      Finsupp.weight (Sum.elim 0 (index_to_nat_witt_coefficient_bounds p) : Φ ⊕ index_type_witt_coefficient_bounds s m → ℕ) b +
      (D * p ^ m - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ index_type_witt_coefficient_bounds s m → ℕ) b) ≤ (D + k) * p ^ m := by
    rw [add_mul]; omega
  exact_mod_cast this

theorem aeval_reindex_scaling {K S : Type} [CommRing K] [CommRing S] [Algebra K S] (N : ℕ)
    (R : MvPolynomial (Φ ⊕ index_type_witt_coefficient_bounds s m) K) (hN : valuation_weight_filtration.mv_polynomial_weight_bounded (Sum.elim 1 0) N R)
    (Z : tree_node_tree_pullback_submodule (fun _ : tower_data_probabilistic_independence_bounds Φ s => m + 1) → S) (y : Φ ⊕ index_type_witt_coefficient_bounds s m → S) (a : S) (ha : a * Z distinguished_extra_variable = 1)
    (hg : ∀ g, y (.inl g) = a * Z (index_shift_embedding_polynomial_reindexing_weight (.inl g))) (hl : ∀ x, y (.inr x) = Z (index_shift_embedding_polynomial_reindexing_weight (.inr x))) :
    a ^ N * aeval Z (reindex_polynomial_polynomial_reindexing_weight N R) = aeval y R := by
  conv_rhs => rw [R.as_sum]
  rw [reindex_polynomial_polynomial_reindexing_weight, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hle := hN b hb
  have hy : ∀ x, y x = a ^ ((Sum.elim 1 0 : Φ ⊕ index_type_witt_coefficient_bounds s m → ℕ) x) * Z (index_shift_embedding_polynomial_reindexing_weight x) := by
    rintro (g | x) <;> simp [hg, hl]
  have H_product_rule : (b.prod fun x k => y x ^ k) =
      a ^ Finsupp.weight (Sum.elim 1 0 : Φ ⊕ index_type_witt_coefficient_bounds s m → ℕ) b * b.prod fun x k => Z (index_shift_embedding_polynomial_reindexing_weight x) ^ k := by
    simp only [hy, mul_pow, Finsupp.prod_mul, ← pow_mul, Finsupp.weight_apply, smul_eq_mul]
    congr 1
    rw [Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, Finsupp.prod]
    exact Finset.prod_congr rfl fun x _ => by rw [mul_comm]
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_add_index' (h := fun i k => Z i ^ k) (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_mapDomain_index (h := fun i k => Z i ^ k) (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (h := fun i k => Z i ^ k) (pow_zero _), H_product_rule]
  have hsplit : a ^ N * Z distinguished_extra_variable ^ (N - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ index_type_witt_coefficient_bounds s m → ℕ) b) =
      a ^ Finsupp.weight (Sum.elim 1 0 : Φ ⊕ index_type_witt_coefficient_bounds s m → ℕ) b := by
    calc _ = a ^ (Finsupp.weight (Sum.elim 1 0 : Φ ⊕ index_type_witt_coefficient_bounds s m → ℕ) b +
          (N - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ index_type_witt_coefficient_bounds s m → ℕ) b)) *
          Z distinguished_extra_variable ^ (N - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ index_type_witt_coefficient_bounds s m → ℕ) b) := by
          rw [Nat.add_sub_cancel' hle]
      _ = _ := by rw [pow_add, mul_assoc, ← mul_pow, ha, one_pow, mul_one]
  calc _ = algebraMap K S (R.coeff b) * (a ^ N * Z distinguished_extra_variable ^
        (N - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ index_type_witt_coefficient_bounds s m → ℕ) b)) *
        b.prod fun x k => Z (index_shift_embedding_polynomial_reindexing_weight x) ^ k := by ring
    _ = _ := by rw [hsplit]; ring

end system_height_transfer

open system_height_transfer in
theorem witt_vector_congruence_transfer_main : Witt_vector_congruence_transfer := by
  unfold Witt_vector_congruence_transfer
  intro γ Φ B _ s 𝓜 I hM p _ c hc 𝒜 _ _ g ρ M hU l m D k Q κ h_val_bound_29
  obtain ⟨R₀, hD, hk, hR₀⟩ := h_val_bound_29
  refine ⟨reindex_polynomial_polynomial_reindexing_weight (D * p ^ m) R₀, reindexed_poly_in_ideal p D k R₀ hD hk, ?_⟩
  unfold combinatorial_data_structure.witt_vector_height_bounds
  intro S _ _ T Θ v u c' hdl hW slope_eq_lambda
  obtain ⟨hfr, bounded_integral_power_and_root, h_z_eval, huniv⟩ := hU
  let τ : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →+* WittVector p S := WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S)
  have h_t_mem_invariant : ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I (τ ∘ c) := fun q hq => by
    have h := MvPolynomial.comp_aeval_apply (f := c) τ.toIntAlgHom q
    rw [hc q hq, map_zero] at h
    exact h.symm
  obtain ⟨χ₀, h_chi, h_univ_witness⟩ := huniv (WittVector p S) τ T Θ v hdl hW slope_eq_lambda
  obtain ⟨-, hinv, hT, -, -⟩ := hM (WittVector p S) (τ ∘ c) T Θ v h_t_mem_invariant hdl hW slope_eq_lambda
  let χ : 𝒜 →+* TruncatedWittVector p (m + 1) S := (WittVector.truncate (m + 1)).comp χ₀
  have hχ : ∀ f, χ (M.gen f) = WittVector.truncate (m + 1) (v f) := fun f => by
    simp only [χ, RingHom.comp_apply, h_univ_witness]
  have hR := hR₀ S χ (u κ.side : WittVector p S) (fun i => κ.sub_fin_succ 𝓜 v u (.inr (.inl (some i))))
    (fun i => (κ.sub_fin_succ 𝓜 v u (.inr (.inr i))).coeff 0)
    (fun a => by simp only [χ, RingHom.comp_apply, h_chi, RingHom.id_apply]; rfl)
    ((u κ.side).isUnit.map WittVector.constantCoeff)
    (fun i => by
      simp only [combinatorial_data_structure.sub_fin_succ, Sum.elim_inr, Sum.elim_inl, Option.elim]
      rw [← WittVector.mul_coeff_zero]
      have h : v (𝓜.inv (𝓜.fr κ.frame i)) *
          ((u κ.side ^ (κ.e i + κ.ε) : (WittVector p S)ˣ) : WittVector p S) *
          (v (𝓜.fr κ.frame i) * ((u κ.side ^ (-κ.e i) : (WittVector p S)ˣ) : WittVector p S)) =
          ((u κ.side : WittVector p S) ^ κ.ε) := by
        calc _ = (v (𝓜.fr κ.frame i) * v (𝓜.inv (𝓜.fr κ.frame i))) *
              ((u κ.side ^ (κ.e i + κ.ε) * u κ.side ^ (-κ.e i) : (WittVector p S)ˣ) : WittVector p S) := by
              rw [Units.val_mul]; ring
          _ = _ := by
              rw [hinv, one_mul, ← zpow_add, show κ.e i + κ.ε + -κ.e i = (κ.ε : ℤ) by ring, zpow_natCast,
                Units.val_pow_eq_pow_val]
      rw [h, ← WittVector.constantCoeff_apply, map_pow, WittVector.constantCoeff_apply])
    (fun i => by
      rw [hfr, hχ, ← map_pow, ← map_mul]
      congr 1
      simp only [combinatorial_data_structure.sub_fin_succ, Sum.elim_inr, Sum.elim_inl, Option.elim]
      have h : (u κ.side : WittVector p S) ^ (κ.e i).toNat *
          ((u κ.side ^ (-κ.e i) : (WittVector p S)ˣ) : WittVector p S) =
          (u κ.side : WittVector p S) ^ (-κ.e i).toNat := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_pow_eq_pow_val, ← zpow_natCast,
          ← zpow_natCast (n := (-κ.e i).toNat), ← zpow_add]
        congr 2
        omega
      rw [← h]; ring)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun i => (χ (M.gen (M.fr M.root i))).out) Q = ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ T Q := by
    simp only [ev]
    refine congrArg (fun F => aeval F Q) (funext fun w => ?_)
    rw [hfr, bounded_integral_power_and_root, hχ, hT]
    have h := TruncatedWittVector.coeff_out (WittVector.truncate (m + 1) (T w.1.1)) ⟨w.1.2, w.2⟩
    rw [WittVector.coeff_truncate] at h
    exact h
  have hph : (χ (M.jac_times_prod κ.frame)).coeff 0 = (v (𝓜.lattice_elem_from_scalars κ.frame)).coeff 0 := by
    rw [h_z_eval, hχ, WittVector.coeff_truncate, Fin.val_zero]
  rw [homogeneous_form_eval_diophantine_approximation_main_2, hph] at hR
  have htop : (v κ.top).coeff 0 * (v (𝓜.inv κ.top)).coeff 0 = 1 := by
    rw [← WittVector.mul_coeff_zero, hinv, WittVector.one_coeff_zero]
  have heval := aeval_reindex_scaling (D * p ^ m) R₀ hD (fun w => (κ.sub_fin_succ 𝓜 v u w.1.1).coeff w.1.2)
    (Sum.elim (fun a => (χ (M.gen a)).coeff 0) (witt_coeff_extraction_witt_coefficient_bounds p (u κ.side : WittVector p S)
      (fun i => κ.sub_fin_succ 𝓜 v u (.inr (.inl (some i)))) fun i => (κ.sub_fin_succ 𝓜 v u (.inr (.inr i))).coeff 0))
    ((v κ.top).coeff 0)
    (by simp only [distinguished_extra_variable, combinatorial_data_structure.sub_fin_succ, Sum.elim_inl, Option.elim, one_mul]; exact htop)
    (fun f => by
      simp only [Sum.elim_inl, hχ, index_shift_embedding_polynomial_reindexing_weight, combinatorial_data_structure.sub_fin_succ, Option.elim]
      rw [WittVector.coeff_truncate, Fin.val_zero, WittVector.mul_coeff_zero, mul_left_comm, htop, mul_one])
    (by rintro (⟨_ | i, j⟩ | i) <;> rfl)
  have u_le_u_sq : (u κ.side : WittVector p S).coeff 0 * (((u κ.side)⁻¹ : (WittVector p S)ˣ) : WittVector p S).coeff 0 =
      1 := by
    rw [← WittVector.mul_coeff_zero, Units.mul_inv, WittVector.one_coeff_zero]
  have hg0 : (κ.defect_term 𝓜 l D v u).coeff 0 = (v (𝓜.lattice_elem_from_scalars κ.frame)).coeff 0 ^ l * (v κ.top).coeff 0 ^ D *
      (((u κ.side)⁻¹ : (WittVector p S)ˣ) : WittVector p S).coeff 0 ^ κ.N := by
    simp only [combinatorial_data_structure.defect_term, Units.val_pow_eq_pow_val, ← WittVector.constantCoeff_apply, map_mul, map_pow]
  change _ = _ * aeval (fun w => (κ.sub_fin_succ 𝓜 v u w.1.1).coeff w.1.2) (reindex_polynomial_polynomial_reindexing_weight (D * p ^ m) R₀)
  rw [Nat.add_sub_cancel, hg0]
  have h1 : ((((u κ.side)⁻¹ : (WittVector p S)ˣ) : WittVector p S).coeff 0 ^ κ.N) ^ p ^ m *
      ((u κ.side : WittVector p S).coeff 0 ^ κ.N) ^ p ^ m = 1 := by
    rw [← mul_pow, ← mul_pow, mul_comm, u_le_u_sq, one_pow, one_pow]
  calc _ = ((((u κ.side)⁻¹ : (WittVector p S)ˣ) : WittVector p S).coeff 0 ^ κ.N) ^ p ^ m *
        (((u κ.side : WittVector p S).coeff 0 ^ κ.N) ^ p ^ m * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ T Q) := by
        rw [← mul_assoc, h1, one_mul]
    _ = _ := by
        rw [← pow_mul ((u κ.side : WittVector p S).coeff 0), hR, ← heval]
        simp only [pow_mul]
        ring

end bounded_height_framework.V.height_bound_assembly
