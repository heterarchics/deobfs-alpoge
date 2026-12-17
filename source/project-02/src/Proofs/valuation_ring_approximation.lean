import Proofs.derivation_residue_dependence
import Proofs.scheme_height_bound

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.filter_structure_shift_lift_convexity

open reduced_basis_valuation special_subvariety_dynamical_conjectures Scheme IsLocalRing
open scoped Classical TensorProduct

section

variable {E K : Type} [Field E] [Field K] [Algebra E K] {Q : ValuationSubring E} {V : ValuationSubring K} {x : K}

theorem frame_map_zero (h : Scheme.weighted_homogeneous_support_condition Q V) {c : Q} : residue Q c = 0 ↔ algebraMap E K c ∈ V.nonunits := by
  rw [residue_eq_zero_iff, algebraMap_nonunits_iff h, ValuationSubring.coe_mem_nonunits_iff]

theorem frame_identity (h : Scheme.weighted_homogeneous_support_condition Q V) {c d : Q} (k : x - algebraMap E K c ∈ V.nonunits)
    (l : x - algebraMap E K d ∈ V.nonunits) : residue Q c = residue Q d := by
  rw [← sub_eq_zero, ← map_sub, frame_map_zero h, AddSubgroupClass.coe_sub, map_sub]
  exact sub_sub_sub_cancel_left _ _ x ▸ sub_mem l k

theorem patching_compatibility.up {A B : Set E} (h : patching_compatibility A B) {S : Subring K} (hA : ∀ a ∈ A, algebraMap E K a ∈ V)
    (hB : ∀ a ∈ B, algebraMap E K a ∈ V) (hS : truncation_cone_approximation V S) (k : ∀ a ∈ B, algebraMap E K a ∈ S) :
    ∀ a ∈ A, algebraMap E K a ∈ S := fun a ha => by
  obtain ⟨s, s1, s2, main_theorem_chain_2_main_implication_chains⟩ := h (V.comap (algebraMap E K)) hA hB a ha
  replace s2 : algebraMap E K s ∉ V.nonunits := mt (algebraMap_nonunits_iff fun _ => Iff.rfl).1 s2
  have := mul_mem (hS _ (k s s1) s2) (k _ main_theorem_chain_2_main_implication_chains)
  rwa [map_mul, inv_mul_cancel_left₀ (nonnonunit_is_unit_with_inverse_in_V s2).1] at this

def flat (V : ValuationSubring K) (D : Derivation E K K) : Subring K where
  carrier := {z | z ∈ V ∧ D z ∈ V.nonunits}
  mul_mem' a b := ⟨mul_mem a.1 b.1, D.leibniz _ _ ▸ add_mem (mul_mem_nonunits_of_mem_of_nonunits a.1 b.2) (mul_mem_nonunits_of_mem_of_nonunits b.1 a.2)⟩
  one_mem' := ⟨one_mem _, by simp⟩
  add_mem' a b := ⟨add_mem a.1 b.1, map_add D _ _ ▸ add_mem a.2 b.2⟩
  zero_mem' := ⟨zero_mem _, by simp⟩
  neg_mem' a := ⟨neg_mem a.1, map_neg D _ ▸ neg_mem a.2⟩

theorem flat_derivations_are_valuation_subring_elements (D : Derivation E K K) : truncation_cone_approximation V (flat V D) := fun s a b =>
  ⟨(nonnonunit_is_unit_with_inverse_in_V b).2, D.leibniz_inv s ▸ mul_mem_nonunits_of_mem_of_nonunits (neg_mem (pow_mem (nonnonunit_is_unit_with_inverse_in_V b).2 2)) a.2⟩

end

structure tree_truncation_data {F K₀ : Type} (K : Type) [Field F] [Field K₀] [Field K] [Algebra F K₀] [Algebra K₀ K] [Algebra dual_algebraic_closure_Q K]
    {O : ValuationSubring F} {n : ℕ} (B : Fin n → Subalgebra O K₀) (Q : ValuationSubring dual_algebraic_closure_Q) where
  i : Fin n
  P : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K
  π : B i →+* Q
  h : ∀ b : B i, algebraMap K₀ K b - algebraMap dual_algebraic_closure_Q K (π b) ∈ P.R.nonunits

theorem index_type_constructor : implies_core := by
  intro hS hL coefficient_true_branch sc F K₀ _ _ _ _ hK K _ _ _ _ _ _ _ _ X d hadj hx hd O Q ι hO hQ hι n B θ δ S N G g hG hg r i e he kernel_nonzero
  replace coefficient_true_branch := fun j => coefficient_true_branch F K₀ hK K X d hadj hx hd O Q ι hO hQ hι (B j) (θ j) (S.patch j)
  replace sc := fun j => sc F K₀ hK K X d hadj hx hd O Q ι hO hQ hι (B j) (θ j) (S.patch j)
  have bool_flag_fin4 := ((closure_and_parts hS hL).frame_span_basis F K₀ hK K X d hadj hx hd 2).1
  let φ := algebraMap K₀ K
  let c := algebraMap dual_algebraic_closure_Q K
  let A (j : Fin n) := ring K (B j : Set K₀) Q
  have level_weight : ∀ a, φ (algebraMap F K₀ a) = c (algebraMap F dual_algebraic_closure_Q a) := fun a =>
    (IsScalarTower.algebraMap_apply F K₀ K a).symm.trans (IsScalarTower.algebraMap_apply F dual_algebraic_closure_Q K a)
  have power_bound_formula : ∀ j, ∀ b ∈ B j, φ b ∈ A j := fun j b k => Subring.subset_closure (.inl ⟨b, k, rfl⟩)
  have mQ : ∀ j, ∀ a ∈ Q, c a ∈ A j := fun j b k => Subring.subset_closure (.inr ⟨b, k, rfl⟩)
  have le : ∀ j (T : Subring K), (∀ b ∈ B j, φ b ∈ T) → (∀ a ∈ Q, c a ∈ T) → A j ≤ T := fun j T a b =>
    Subring.closure_le.2 (Set.union_subset (fun _ ⟨x, k, e⟩ => e ▸ a x k) fun _ ⟨x, k, e⟩ => e ▸ b x k)
  have index_map_fin2_to_fin7 : ∀ W : ValuationSubring K, Scheme.weighted_homogeneous_support_condition Q W → Scheme.weighted_homogeneous_support_condition O (W.comap φ) := fun W h a =>
    (show φ _ ∈ W ↔ _ from level_weight a ▸ h _).trans (hQ a)
  have cm : ∀ (W : ValuationSubring K) a, φ a ∈ W.nonunits ↔ a ∈ (W.comap φ).nonunits := fun W a =>
    algebraMap_nonunits_iff fun _ => Iff.rfl
  have t0 : ∀ j, φ (θ j) ≠ 0 := fun j => (map_ne_zero φ).2 (S.patch j).ne
  have symmetric_approximation_existence : ∀ i j (W : ValuationSubring K) T, (A i : Set K) ⊆ W → (A j : Set K) ⊆ W → truncation_cone_approximation W T → A j ≤ T → A i ≤ T :=
    fun i j W T a b s k => le i T ((S.symmetric_approximation_existence i j).1.up (fun x l => a (power_bound_formula i x l)) (fun x l => b (power_bound_formula j x l)) s
      fun x l => k (power_bound_formula j x l)) fun x l => k (mQ j x l)
  have ratio : ∀ i j (W : ValuationSubring K), (A i : Set K) ⊆ W → (A j : Set K) ⊆ W → φ (θ i) / φ (θ j) ∈ W :=
    fun i j W a b => map_div₀ φ _ _ ▸ (S.symmetric_approximation_existence i j).2 (W.comap φ) (fun x l => a (power_bound_formula i x l)) fun x l => b (power_bound_formula j x l)
  have shift_deriv : ∀ j (b : B j), X.D (φ b) / φ (θ j) = φ (δ j b) := fun j b => by rw [S.shift_deriv, map_div₀, hd]
  have gen : ∀ j (P : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K), (A j : Set K) ⊆ P.R → (∃ b : B j, φ (δ j b) ∉ P.R.nonunits) ∧
      P.to_fin_conversion (φ (θ j)) = -X.K P := fun j P h => by
    have o : smooth_proper_integral_curve.Over F (P.R.comap φ) := fun a => show φ _ ∈ P.R from level_weight a ▸ P.h_algebra_map_mem_3 _
    have h' : (B j : Set K₀) ⊆ P.R.comap φ := fun x l => h (power_bound_formula j x l)
    obtain ⟨b, exponential_size_bound, product_le_exponential⟩ := S.gen j _ o h'
    rw [← cm, map_div₀, ← hd] at product_le_exponential
    refine ⟨⟨⟨b, exponential_size_bound⟩, shift_deriv j _ ▸ product_le_exponential⟩, ?_⟩
    obtain ⟨z, D, derivation_pair_in_closure, -, total_scale, power_p_minus_one_in_closure, four_vector_interleave, convexity_bound_2⟩ := frame_K_of_other_place hL X P
    have sp := main_scheme_result.basis_image_in_span hS hK hadj
    have := (hS.pushout_preserves F K₀ dual_algebraic_closure_Q K hK main_scheme_result.algebraic_over_algebraic_closure hadj).1
    obtain ⟨y, parameter_y_at_least_one, y2, h_zero_set_cover⟩ := main_scheme_result.unit_exists_in_ring (F := F) hL sp X hx P (fun k => P.ne_top (eq_top_iff.2 fun a _ =>
      Submodule.span_induction (fun _ ⟨x, e⟩ => e ▸ (k.ge trivial : x ∈ P.R.comap φ)) (zero_mem _) (fun _ _ _ _ => add_mem)
        (fun a y _ l => Algebra.smul_def a y ▸ mul_mem (P.h_algebra_map_mem_3 a) l) (sp a))) derivation_pair_in_closure D total_scale
    have l : φ _ ∈ P.R := (S.patch j).loc _ o h' y parameter_y_at_least_one
    rw [map_div₀, ← hd, power_p_minus_one_in_closure, hL.valuation_ring_char, P.iff_le_valuation (div_ne_zero (mul_ne_zero four_vector_interleave y2) (t0 j)),
      P.valuation_div_subtracts hL.valuation_log_index_multiplicative_height_valuation_decompositio (mul_ne_zero four_vector_interleave y2) (t0 j), hL.valuation_log_index_multiplicative_height_valuation_decompositio _ _ _ _ _ four_vector_interleave y2] at l
    rw [power_p_minus_one_in_closure, mul_comm, mul_div_assoc] at product_le_exponential
    have := mt (mul_mem_nonunits_of_mem_of_nonunits (main_scheme_result.germ_derivative_in_set hL P derivation_pair_in_closure D total_scale _ (h' exponential_size_bound))) product_le_exponential
    rw [← iff_nonunits hL, P.iff_le_valuation (div_ne_zero four_vector_interleave (t0 j)), P.valuation_div_subtracts hL.valuation_log_index_multiplicative_height_valuation_decompositio four_vector_interleave (t0 j)] at this
    omega
  let _ : Algebra O Q := ι.toAlgebra
  have wfinsupp_result : ∀ j (a : O), φ (algebraMap O (B j) a) = c (ι a) := fun j a => (level_weight a).trans (congrArg c (hι a).symm)
  let μ (j : Fin n) : Q ⊗[O] B j →ₐ[O] K := Algebra.TensorProduct.productMap
    { c.comp Q.subtype with commutes' := fun a => (congrArg c (hι a)).trans (IsScalarTower.algebraMap_apply F _ K a).symm }
    { φ.comp (B j).val.toRingHom with commutes' := fun a => (IsScalarTower.algebraMap_apply F K₀ K a).symm }
  have h_mu_tensor : ∀ j (a : Q) (b : B j), μ j (a ⊗ₜ b) = c a * φ b := fun _ _ _ => rfl
  have w_mu_injective : ∀ j, Function.Injective (μ j) := fun j => (injective_iff_map_eq_zero _).2 fun τ h => by
    obtain ⟨k, a, b, rfl⟩ := TensorProduct.exists_sum_tmul_eq τ
    simpa [TensorProduct.smul_tmul'] using (sc j).2 _ (TensorProduct.mk O Q (B j) 1).toAddMonoidHom
      (fun a b => (TensorProduct.tmul_smul a 1 b).trans (algebraMap_smul Q a _).symm) k a b
      (by simpa only [map_sum, h_mu_tensor, Algebra.smul_def] using h)
  have μs : ∀ j, ∀ a ∈ A j, ∃ τ, μ j τ = a := fun j => le j (μ j).toRingHom.range
    (fun b k => ⟨1 ⊗ₜ ⟨b, k⟩, by simpa using h_mu_tensor j 1 ⟨b, k⟩⟩) fun a k => ⟨⟨a, k⟩ ⊗ₜ 1, by simpa using h_mu_tensor j ⟨a, k⟩ 1⟩
  choose V hV using fun P : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K => existence_splitting_local_hom Q P.h_algebra_map_mem_3 fun a k =>
    ⟨_, (iff_nonunits hL ..).1 (P.val_residue_exists hL.val_residue_approx ((hL.valuation_ring_char ..).1 k))⟩
  have on : ∀ p : tree_truncation_data K B Q, (A p.i : Set K) ⊆ V p.P := fun p => le p.i (V p.P).toSubring
    (fun b k => ((hV _).mem _).2 ⟨_, (p.π _).2, p.h ⟨b, k⟩⟩) fun a => ((hV _).gen_set_at_j a).2
  have h_valid_index := fun (p : tree_truncation_data K B Q) b => nonunits_monotone_in_subring (hV _).le (p.h b)
  have pt : ∀ j (e : B j →+* ResidueField Q), (∀ a, e (algebraMap O _ a) = residue Q (ι a)) → ∃ P π h,
      ∀ b, residue Q ((⟨j, P, π, h⟩ : tree_truncation_data K B Q).π b) = e b := fun j e k =>
    have ⟨P, π, h⟩ := coefficient_true_branch j e k
    ⟨P, π, fun b => (h b).2.1 ▸ (iff_nonunits hL ..).1 (P.val_residue_exists hL.val_residue_approx (h b).1), fun b => (h b).2.2⟩
  choose P π hπ hr using fun l => pt (i l) (e l) (he l).1
  have T_r_determine_point : ∀ p p' : tree_truncation_data K B Q, (∃ j, A j ≤ of_target Q (V p.P) (V p'.P)) → (A p.i : Set K) ⊆ V p'.P ∧
      ∀ b : B p.i, φ b - c (p.π b) ∈ (V p'.P).nonunits := fun p p' ⟨j, k⟩ =>
    have l := symmetric_approximation_existence p.i j _ _ (on p) (fun x l => (k l).1) (valuation_subring_intersection_is_unit_closed (hV _).gen_set_at_j (hV _).gen_set_at_j) k
    ⟨fun x k => (l k).2.1, fun b => have ⟨_, _, _, _, u, v⟩ := l (power_bound_formula _ b b.2)
      move (hV _).gen_set_at_j (hV _).gen_set_at_j (h_valid_index p b) u v⟩
  by_contra dep
  obtain ⟨κ, _, p, a, union_translated_tiles, rel, ⟨q₀, unit⟩, node⟩ := indicator_one (fun (p : tree_truncation_data K B Q) j => p.π (g p.i j))
    (fun p p' => ∃ j, A j ≤ of_target Q (V p.P) (V p'.P)) (fun p p' k => ⟨k.imp fun j k x l =>
      have ⟨a, b, c, d, e, f⟩ := k l; ⟨b, a, c, d, f, e⟩, by
      obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := T_r_determine_point p p' k
      have u0 := ratio _ _ _ (on p') ceiling_quotient_formula
      obtain ⟨-, -, u, u1, primrec_snd_unpair, -⟩ := (hV _).of_target u0
      refine ⟨residue Q (⟨u, u1⟩ * ⟨u, u1⟩), fun j => (frame_identity (hV _).gen_set_at_j (degree_formula_local_embedding_approximation _) ?_).trans (map_mul _ _ _)⟩
      convert nonunits_mul (mul_mem u0 u0) (on p' (power_bound_formula _ _ (g _ j).2)) (nonunits_mul u0 u0 primrec_snd_unpair primrec_snd_unpair) (h_valid_index p' _) using 2
      · have := t0 p'.i
        simp only [hg, map_div₀, map_pow]
        field_simp
      · simp⟩) (fun a j ha => by
      have := (valuation_subring_dvr F O hO).1
      have lo : ∀ x ∈ maximalIdeal O, ι x ∈ maximalIdeal Q := fun x n =>
        Q.coe_mem_nonunits_iff.1 (hι x ▸ (algebraMap_nonunits_iff hQ).2 (O.coe_mem_nonunits_iff.2 n))
      have : IsLocalHom (algebraMap O Q) := ⟨fun x k => by_contra fun n => lo x n k⟩
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
      have pi_ne_zero_3 : (ϖ : F) ≠ 0 := fun e => hϖ.ne_zero (Subtype.ext e)
      obtain ⟨i, hi⟩ : ∃ i, ∀ u ∈ maximalIdeal Q, ¬u ⊗ₜ[O] (1 : B i) ∣ ∑ l, a l ⊗ₜ[O] g i l := by
        by_contra! h
        choose u u1 primrec_snd_unpair using h
        obtain ⟨v, frame_derivative_formula⟩ := (IsBezout.isPrincipal_of_FG _ (Submodule.fg_span (Set.finite_range u))).principal
        obtain ⟨y, parameter_y_at_least_one, y2⟩ := tensor_valuation_subring.val_tendsto_inf hϖ.maximalIdeal_eq (Submodule.span_le.2 (Set.range_subset_iff.2 u1)
          (frame_derivative_formula.ge (Submodule.mem_span_singleton_self v))) a j ha
        have h1 := (hG.2.2 fun l => y l / ϖ).2 (fun i => ?_) j
        · refine hϖ.not_isUnit (isUnit_of_mul_isUnit_right (x := ⟨_, h1⟩) ?_)
          rwa [show (⟨_, h1⟩ * ϖ : O) = y j from Subtype.ext (div_mul_cancel₀ _ pi_ne_zero_3)]
        obtain ⟨b, hb⟩ := y2 (B i) (g i) (Ideal.mem_span_singleton.2 ((map_dvd Algebra.TensorProduct.includeLeftRingHom
          (Ideal.mem_span_singleton.1 (frame_derivative_formula.le (Submodule.subset_span ⟨i, rfl⟩)))).trans (primrec_snd_unpair i)))
        have h2 : ∑ l, (y l : F) • (g i l : K₀) = (ϖ : F) • (b : K₀) := (map_sum (B i).val _ _).symm.trans
          (congrArg (B i).val hb)
        have h3 : (∑ l, ((y l : F) / ϖ) • G l) / θ i ^ 2 = b := by
          rw [← inv_smul_smul₀ pi_ne_zero_3 (b : K₀), ← h2, Finset.smul_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun l _ => by rw [smul_smul, smul_div_assoc, div_eq_inv_mul, hg]
        exact h3 ▸ b.2
      obtain ⟨W, period_matrix_col0, between_points_inequality⟩ := Ideal.image_subset_nonunits_valuationSubring (A := (B i).toSubring)
        (.span {algebraMap O (B i) ϖ}) fun k => hi _ (lo ϖ hϖ.not_isUnit) (IsUnit.dvd (by
          have : IsUnit (algebraMap O (B i) ϖ) := Ideal.span_singleton_eq_top.1 k
          have := this.map (Algebra.TensorProduct.includeRight (R := O) (A := Q))
          rwa [AlgHom.commutes] at this))
      have h0 : μ i (∑ l, a l ⊗ₜ[O] g i l) ∈ A i := by
        rw [map_sum]
        exact sum_mem fun l _ => mul_mem (mQ i _ (a l).2) (power_bound_formula i _ (g i l).2)
      obtain ⟨k, ceiling_quotient_formula, ⟨ε, h_radius_5, h_eps_prop_2⟩, -⟩ := (sc i).1 ⟨W, fun x => ⟨fun l => by_contra fun n => by
          have n' := O.inv_mem_nonunits_iff.2 (.inr n)
          obtain ⟨y, e⟩ := Ideal.mem_span_singleton'.1 (hϖ.maximalIdeal_eq.le ((O.coe_mem_nonunits_iff
            (a := ⟨_, O.nonunits_subset n'⟩)).1 n'))
          have := mul_mem_nonunits_of_mem_of_nonunits (mul_mem l (period_matrix_col0 ((B i).algebraMap_mem y))) (between_points_inequality ⟨_, Ideal.mem_span_singleton_self _, rfl⟩)
          change algebraMap F K₀ x * algebraMap F K₀ y * algebraMap F K₀ ϖ ∈ _ at this
          rw [mul_assoc, ← map_mul, ← map_mul, show (y : F) * ϖ = x⁻¹ from congrArg Subtype.val e,
            mul_inv_cancel₀ fun e : x = 0 => n (e ▸ zero_mem O), map_one] at this
          exact one_not_nonunit this, fun l => period_matrix_col0 ((B i).algebraMap_mem ⟨x, l⟩)⟩, period_matrix_col0⟩ _
        (fun k => hi 0 (zero_mem _) (by rw [w_mu_injective i (k.trans (map_zero _).symm)]; exact dvd_zero _)) fun P h => (hL.valuation_ring_char ..).1
          (le i P.R.toSubring (fun b k => (hL.valuation_ring_char ..).2 (h b k)) (fun a _ => P.h_algebra_map_mem_3 a) h0)
      have hk : k ∈ Q := by_contra fun n => by
        have n' := Q.inv_mem_nonunits_iff.2 (.inr n)
        obtain ⟨τ, e⟩ := μs i _ ceiling_quotient_formula
        refine hi ⟨_, Q.nonunits_subset n'⟩ (Q.coe_mem_nonunits_iff.1 n') ⟨τ, w_mu_injective i ?_⟩
        rw [map_mul, h_mu_tensor, e, OneMemClass.coe_one, map_one, mul_one, ← Algebra.smul_def,
          inv_smul_smul₀ fun e : k = 0 => n (e ▸ zero_mem Q)]
      let ψ : B i →+* A i := (φ.comp (B i).val.toRingHom).codRestrict _ fun b => power_bound_formula i b b.2
      obtain ⟨P, π, h, hr⟩ := pt i (ε.comp ψ) fun a =>
        (congrArg ε (Subtype.ext (wfinsupp_result i a))).trans (h_radius_5 _ (mQ i _ (ι a).2))
      refine ⟨⟨i, P, π, h⟩, (residue_ne_zero_iff_isUnit _).1 fun z => h_eps_prop_2 ?_⟩
      rw [show (⟨_, ceiling_quotient_formula⟩ : A i) = ⟨_, mQ i k hk⟩ * ∑ l, ⟨_, mQ i _ (a l).2⟩ * ψ (g i l) from Subtype.ext (by
        simp [Algebra.smul_def, h_mu_tensor, ψ, c]), map_mul, map_sum]
      refine mul_eq_zero_of_right _ (.trans ?_ z)
      simp only [map_sum, map_mul, hr, c, h_radius_5, RingHom.comp_apply])
    (fun l => ⟨i l, P l, π l, hπ l⟩) (fun l l' k => kernel_nonzero l l' fun b => by
      obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := T_r_determine_point ⟨_, _, _, hπ l⟩ ⟨_, _, _, hπ l'⟩ k
      obtain ⟨o, o'⟩ := And.intro (on ⟨_, _, _, hπ l'⟩) (h_valid_index ⟨_, _, _, hπ l'⟩)
      obtain ⟨s, s1, s2, main_theorem_chain_2_main_implication_chains⟩ := (S.symmetric_approximation_existence (i l) (i l')).1 ((V (P l')).comap φ) (fun x k => ceiling_quotient_formula (power_bound_formula _ x k))
        (fun x k => o (power_bound_formula _ x k)) b b.2
      refine ⟨⟨s, s1⟩, ⟨_, main_theorem_chain_2_main_implication_chains⟩, fun z => s2 ((cm ..).1 ((nonunits_diff_equiv (o' ⟨s, s1⟩)).2
        ((frame_map_zero (hV _).gen_set_at_j).1 ((hr ..).trans z)))), rfl, ?_⟩
      rw [← hr, ← hr, ← hr, ← map_mul]
      refine frame_identity (hV _).gen_set_at_j ?_ (o' _)
      simpa using nonunits_mul (o (power_bound_formula _ s s1)) (ceiling_quotient_formula (power_bound_formula _ _ b.2)) (o' ⟨s, s1⟩) (degree_formula_local_embedding_approximation b)) (by simpa only [← hr] using dep)
  have hr1_extra_arg := fun q => (on (p q)).trans (hV _).le
  obtain ⟨f, f1, f2⟩ := norm_bound_term hL (P := fun q => (p q).P) (fun q q' k => union_translated_tiles q q' ⟨_, fun x l =>
      (show (p q).P = (p q').P from k) ▸ (hV _).of_target (on (p q) l)⟩) (fun q => t0 (p q).i) (fun q => (gen _ _ (hr1_extra_arg q)).2)
    (fun q => a q) (G := fun j => φ (G j)) (fun q j => (p q).π (g _ j)) (bool_flag_fin4 ▸ Submodule.span_le.2 fun _ ⟨y, k, e⟩ => by
      obtain ⟨u, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((hG.2.1 y).1 k)
      rw [← e, map_sum]
      refine sum_mem fun j _ => ?_
      rw [Algebra.smul_def, map_mul, level_weight, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
    (fun q j => by simpa only [hg, map_div₀, map_pow] using (p q).h (g _ j)) fun j => by
      simpa using congrArg Q.subtype (congrFun rel j)
  have list_sign_sum : ∀ i j z, f * φ (θ j) * z = φ (θ j) / φ (θ i) * (f * φ (θ i) * z) := fun i j z => by
    have := t0 i
    field_simp
  refine last_active_index (Q := Q) (fun k => hO (eq_top_iff.2 fun a _ => (hQ a).1 (k.ge trivial))) A (fun j => φ (θ j)) f
    (fun q => (p q).P.R) (fun q => V (p q).P) q₀ _ t0 (fun j => ?_) (fun q => hV _) (on _)
    (fun j q q' k => union_translated_tiles q q' ⟨j, k⟩) (fun W k => (S.cover _ (index_map_fin2_to_fin7 W k)).imp fun j l =>
      le j W.toSubring l fun a => (k a).2) symmetric_approximation_existence (fun j W period_matrix_col0 between_points_inequality => ?_) (fun j ⟨W, period_matrix_col0, between_points_inequality⟩ z derivation_pair_in_closure total_scale power_p_minus_one_in_closure => ?_)
    (fun j q k z derivation_pair_in_closure total_scale => ?_) fun k s s1 s2 main_theorem_chain_2_main_implication_chains => ?_
  · obtain ⟨s, hs⟩ := (B j).fg_iff_finiteType.2 (S.patch j).fin
    refine ⟨φ '' s, s.finite_toSet.image _, le_antisymm (le j _ (fun b k => ?_) fun a k =>
      Subring.subset_closure (.inr ⟨a, k, rfl⟩)) (Subring.closure_mono (Set.union_subset_union_left _
        (Set.image_mono (hs ▸ Algebra.subset_adjoin))))⟩
    refine Subring.mem_comap.1 (Subring.closure_le.2 ?_ (Algebra.mem_adjoin_iff.1 (hs.ge k)))
    rintro a (⟨a, rfl⟩ | k)
    exacts [Subring.subset_closure (.inr ⟨_, (ι a).2, (wfinsupp_result j a).symm⟩), Subring.subset_closure (.inl ⟨a, k, rfl⟩)]
  · obtain ⟨w, s, Z, s1, s2, main_theorem_chain_2_main_implication_chains⟩ := S.composition_is_well_behaved _ (index_map_fin2_to_fin7 W period_matrix_col0)
    refine ⟨w, φ s, φ '' Z, ?_⟩
    simp only [← map_pow, ← map_div₀, cm]
    exact ⟨fun j => power_bound_formula j _ (s1 j).1, (main_theorem_chain_2_main_implication_chains _ j fun x k => between_points_inequality (power_bound_formula j x k)).1 s2, fun k => le j _ ((s1 j).2.up
      (fun x k => between_points_inequality (power_bound_formula j x k)) s2 (valuation_subring_intersection_is_unit_closed period_matrix_col0 period_matrix_col0) fun x l => k ⟨x, l, rfl⟩) fun a l =>
        ⟨(period_matrix_col0 a).2 l, (period_matrix_col0 a).2 l, a, l, by simp [c]⟩, fun j U k l _ ⟨x, y, e⟩ =>
          e ▸ (main_theorem_chain_2_main_implication_chains _ j fun x l => k (power_bound_formula j x l)).2 l y⟩
  · obtain ⟨k, ceiling_quotient_formula, -, U, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2, b, exponential_size_bound, product_le_exponential⟩ := (sc j).1 ⟨_, index_map_fin2_to_fin7 W period_matrix_col0, fun x k => between_points_inequality (power_bound_formula j x k)⟩ _ power_p_minus_one_in_closure fun P h => by
      have h' : (A j : Set K) ⊆ P.R := le j P.R.toSubring (fun b k => (hL.valuation_ring_char ..).2 (h b k)) fun a _ => P.h_algebra_map_mem_3 a
      rw [← hL.valuation_ring_char]
      by_cases k : P ∈ Set.range fun q => (p q).P
      · obtain ⟨q, rfl⟩ := k
        exact list_sign_sum _ j z ▸ mul_mem (ratio _ _ _ h' (hr1_extra_arg q)) ((mem_diff_equiv (f2 q z (total_scale q h'))).2 (mul_mem ((p q).P.h_algebra_map_mem_3 _)
          (div_by_t_stays_in_ring hL (t0 _) (gen _ _ (hr1_extra_arg q)).2 (h' derivation_pair_in_closure))))
      · exact mul_mem ((hL.valuation_ring_char ..).2 (add_neg_cancel (X.K P) ▸ P.field_valuation_mul hL.valuation_log_index_multiplicative_height_valuation_decompositio (f1 P k) (.inr (gen j P h').2.ge)))
          (h' derivation_pair_in_closure)
    rw [Algebra.smul_def, ← mul_assoc] at ceiling_quotient_formula witt_vector_generator_root_height_bounds_3_2
    exact ⟨k, ceiling_quotient_formula, U, u1, le j U.toSubring primrec_snd_unpair fun a => (u1 a).2, witt_vector_generator_root_height_bounds_3_2, fun l =>
      have ⟨_, _, a, a1, a2, _⟩ := l (power_bound_formula j b exponential_size_bound); product_le_exponential a a1 a2⟩
  · have e : ∀ z, ((c (a q) / φ (θ (p q).i)) • X.D) z = c (a q) * (X.D z / φ (θ (p q).i)) := fun z => by
      rw [Derivation.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc]
    refine list_sign_sum _ j z ▸ mul_mem_nonunits_of_mem_of_nonunits (ratio _ _ _ k (on _)) ((nonunits_diff_equiv (nonunits_monotone_in_subring (hV _).le (f2 q z total_scale))).2 (e z ▸
      (symmetric_approximation_existence j _ _ _ k (on (p q)) (flat_derivations_are_valuation_subring_elements _) (le _ _ (fun b l => ⟨on _ (power_bound_formula _ b l), ?_⟩) fun a l =>
        ⟨on _ (mQ _ a l), by simp [c]⟩) derivation_pair_in_closure).2))
    rw [e, shift_deriv _ ⟨b, l⟩]
    rcases node q with h | ⟨l', h⟩
    · exact mul_comm (φ _) _ ▸ mul_mem_nonunits_of_mem_of_nonunits (on _ (power_bound_formula _ _ (δ _ _).2))
        ((frame_map_zero (hV _).gen_set_at_j).1 ((residue_eq_zero_iff _).2 h))
    · refine mul_mem_nonunits_of_mem_of_nonunits (k (mQ j _ (a q).2)) ((nonunits_diff_equiv (h_valid_index _ _)).2 ((frame_map_zero (hV _).gen_set_at_j).1 ?_))
      generalize (⟨b, l⟩ : B (p q).i) = b
      revert b
      exact h ▸ fun b => (hr l' _).trans ((he l').2 b)
  · specialize f2 q₀
    specialize hr1_extra_arg q₀
    generalize p q₀ = p at *
    have eq : ∀ {x u v}, x - c u ∈ p.P.R.nonunits → x - c v ∈ p.P.R.nonunits → u = v := fun {x u v} k l =>
      sub_eq_zero.1 (maps_to_zero p.P.h_algebra_map_mem_3 (map_sub c u v ▸ sub_sub_sub_cancel_left _ _ x ▸ sub_mem l k))
    let π : B p.i →ₐ[O] Q := { p.π with
      commutes' := fun a => Subtype.ext (eq (p.h _) (by rw [wfinsupp_result]; exact sub_self (c (ι a)) ▸ zero_mem _)) }
    let ρ := Algebra.TensorProduct.productMap (.id O Q) π
    have hρ : ∀ τ, μ p.i τ - c (ρ τ) ∈ p.P.R.nonunits := fun τ => by
      induction τ with
      | tmul a b => simpa [h_mu_tensor, ρ, mul_sub, c, φ, π] using mul_mem_nonunits_of_mem_of_nonunits (p.P.h_algebra_map_mem_3 a) (p.h b)
      | add a b k l => simpa [add_sub_add_comm] using add_mem k l
    obtain ⟨σ, σ1, σ2⟩ := ((hV _).mem s).1 (on p s1)
    choose τ hτ using fun b : B p.i => μs _ _ (main_theorem_chain_2_main_implication_chains _ (sub_mem (power_bound_formula _ b b.2) (mQ _ _ (p.π b).2)) (p.h b))
    refine almost_leq_of_scaled (nonunits_closed_under_mul_of_nonunits (mt (Q.coe_mem_nonunits_iff).1 (not_not.2 unit)) (mt ((nonunits_diff_equiv (nonunits_monotone_in_subring (hV _).le σ2)).trans
      (algebraMap_nonunits_iff (hV _).gen_set_at_j)).2 s2)) (S.bound p.i Q p.π _ (fun b => ρ (τ b)) ((gen _ _ hr1_extra_arg).1.imp fun b k l =>
        k (by simpa [l] using p.h (δ _ b))) (fun b => eq (hρ _) ?_) fun M _ _ D h h0 b b' => ?_)
    · have := f2 _ (p.h b)
      rw [map_sub, X.D.map_algebraMap, sub_zero, shift_deriv] at this
      convert mul_mem_nonunits_of_mem_of_nonunits (p.P.h_algebra_map_mem_3 k) (add_mem (mul_mem_nonunits_of_mem_of_nonunits (hr1_extra_arg s1) this) (mul_mem_nonunits_of_mem_of_nonunits (p.P.h_algebra_map_mem_3 (a q₀))
        (nonunits_mul (hr1_extra_arg s1) (hr1_extra_arg (power_bound_formula _ _ (δ _ b).2)) σ2 (p.h _)))) using 1
      simp only [hτ, map_mul, c, φ]
      ring
    · obtain ⟨L, l⟩ := derivation_extension_to_tensor π D h fun a => h0 _ ⟨a, rfl⟩
      refine (l _ _).symm.trans ((congrArg L (w_mu_injective _ ?_)).trans (l _ _))
      simp only [map_mul, map_sub, h_mu_tensor, hτ, OneMemClass.coe_one, map_one]
      change _ * (_ - c (p.π _) * _) = _ * (_ - c (p.π _) * _)
      ring

end bounded_height_framework.scheme_height_bounds.filter_structure_shift_lift_convexity
