import Proofs.quadratic_form_auxiliary_data
import Proofs.galois_stable_product_condition

namespace matrix_quadratic_forms_2.computable_fin_encoding

open ring_automorphism_lifting.K Matrix galois_stabilizer_spec number_field_discriminant_height_bounds.prime_ideal_containment_set

def fin_function_fin_equiv_sq (g r : ℕ) : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r ≃ Fin (r ^ g * r ^ g) :=
  (finFunctionFinEquiv.prodCongr finFunctionFinEquiv).trans finProdFinEquiv

def slice_function (r c i : ℕ) : ℕ := c / r ^ i % r

def lift (g r c : ℕ) : (Fin g → ℤ) × (Fin g → ℤ) := (fun i => slice_function r (c / r ^ g) i, fun i => slice_function r (c % r ^ g) i)

theorem digit_at_index_recovers_fin {d m : ℕ} (μ : Fin d → Fin m) (j : Fin d) : slice_function m (finFunctionFinEquiv μ) j = μ j := by
  rw [slice_function, ← finFunctionFinEquiv_symm_apply_val, Equiv.symm_apply_apply]

theorem main_implication_chain_1_placeholder {g r : ℕ} (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r) : approximation_hypotheses_valuation_definitions.up b = lift g r (fin_function_fin_equiv_sq g r b) := by
  have := finProdFinEquiv.symm_apply_apply (finFunctionFinEquiv b.1, finFunctionFinEquiv b.2)
  have u : (fin_function_fin_equiv_sq g r b : ℕ) / r ^ g = finFunctionFinEquiv b.1 := congrArg (·.1.1) this
  have v : (fin_function_fin_equiv_sq g r b : ℕ) % r ^ g = finFunctionFinEquiv b.2 := congrArg (·.2.1) this
  simp only [lift, u, v, digit_at_index_recovers_fin, approximation_hypotheses_valuation_definitions.up]

variable {ι A : Type} {t : ℕ} (e : ι ≃ Fin t)

theorem forall_iff_range {p : ℕ → Prop} : (∀ b, p (e b)) ↔ ∀ c ∈ List.range t, p c :=
  (e.surjective.forall (p := fun c => p c)).symm.trans (by simp [Fin.forall_iff])

theorem exists_iff_range {p : ℕ → Prop} : (∃ b, p (e b)) ↔ ∃ c ∈ List.range t, p c :=
  (e.surjective.exists (p := fun c => p c)).symm.trans (by simp [Fin.exists_iff])

theorem map_range_getD_eq (f : ℕ → A) (d : A) (c : Fin t) : ((List.range t).map f).getD c d = f c := by simp

theorem exists_sublist_covering {B : Type} {l : List A} {ρ : A → B} {w : ι → B} (d : A) (h : ∀ b, ∃ a ∈ l, ρ a = w b) :
    ∃ u ∈ number_field_discriminant_height_bounds.recursively_enumerable_predicates_2.list_prefixes_n l t, (fun b => ρ (u.getD (e b) d)) = w := by
  choose f m o using h
  exact ⟨List.ofFn fun c => f (e.symm c),
    number_field_discriminant_height_bounds.recursively_enumerable_predicates_2.list_prefixes_n_mem_iff.2 ⟨List.length_ofFn, List.forall_mem_ofFn_iff.2 fun _ => m _⟩, funext fun b => by simp [o]⟩

noncomputable def mv_to_adjoin (w : List algebraic_closure_Q_galois_stabilizer_arithmetic) (b : ι) : algebraic_closure_Q_galois_stabilizer_arithmetic := w.getD (e b) 0

theorem comp_mul_decomposition {v : Fin t → algebraic_closure_Q_galois_stabilizer_arithmetic} {S : Set (List algebraic_closure_Q_galois_stabilizer_arithmetic)} :
    v ∘ e ∈ Submodule.span algebraic_closure_Q_galois_stabilizer_arithmetic (mv_to_adjoin e '' S) ↔ v ∈ Submodule.span algebraic_closure_Q_galois_stabilizer_arithmetic (list_get_default t '' S) := by
  rw [← Submodule.apply_mem_span_image_iff_mem_span (f := (LinearEquiv.funCongrLeft algebraic_closure_Q_galois_stabilizer_arithmetic algebraic_closure_Q_galois_stabilizer_arithmetic e).toLinearMap)
    (LinearEquiv.injective _), Set.image_image]
  rfl

theorem orthogonality_span_equiv [Fintype ι] {L : List (List algebraic_closure_Q_galois_stabilizer_arithmetic)} {S : Set (List algebraic_closure_Q_galois_stabilizer_arithmetic)} :
    (∀ v, (∀ r ∈ L, v ⬝ᵥ mv_to_adjoin e r = 0) ↔ v ∈ Submodule.span algebraic_closure_Q_galois_stabilizer_arithmetic (mv_to_adjoin e '' S)) ↔
      ∀ v, (∀ r ∈ L, v ⬝ᵥ list_get_default t r = 0) ↔ v ∈ Submodule.span algebraic_closure_Q_galois_stabilizer_arithmetic (list_get_default t '' S) :=
  (e.injective.surjective_comp_right).forall.trans (forall_congr' fun v => iff_congr
    (forall₂_congr fun r _ => Eq.congr_left (comp_equiv_dotProduct_comp_equiv v (list_get_default t r) e)) (comp_mul_decomposition e))

variable {α : Type} [Primcodable α] {g r s x y : α → ℕ}

section
variable {β σ : Type} [Primcodable β] [Primcodable σ] {l : α → List β} {p : α × β → Prop}

theorem computablePred_forall_mem (hp : ComputablePred p) (hl : Computable l) : ComputablePred fun a => ∀ b ∈ l a, p (a, b) :=
  computable_pred_forall_mem_list_computable_function_closure_5 (r := fun a b => p (a, b)) hp hl

theorem computable_filter_of_computable_list [DecidablePred p] (hl : Computable l) (hp : ComputablePred p) :
    Computable fun a => (l a).filter fun b => p (a, b) := computable_list_filter hl (h := fun a b => decide (p (a, b))) hp.decide

theorem computable_map_of_computable_list {f : α × β → σ} (hl : Computable l) (hf : Computable f) :
    Computable fun a => (l a).map fun b => f (a, b) := map hl (h := fun a b => f (a, b)) hf

theorem computable_flat_map_of_computable_list {f : α × β → List σ} (hl : Computable l) (hf : Computable f) :
    Computable fun a => (l a).flatMap fun b => f (a, b) := computable_list_flatMap hl (h := fun a b => f (a, b)) hf

end

@[fun_prop] theorem computable_binary_op_of_computable_args (hr : Computable r) (hx : Computable x) (hy : Computable y) :
    Computable fun a => slice_function (r a) (x a) (y a) := computable_int_mod (map_div_2 hx (pow hr hy)) hr

theorem computable_range_of_pow_expr (hg : Computable g) (hr : Computable r) :
    Computable fun a => List.range (r a ^ g a * r a ^ g a) := computable_list_range_computable_function_closure_5 (mul (pow hr hg) (pow hr hg))

variable (hg : Computable g) (hr : Computable r) (hs : Computable s) (hx : Computable x) (hy : Computable y)
include hg hr hs hx hy

theorem computable_pred_exists_lift_eq_smul {c q : α → ℕ} (hc : Computable c) (hq : Computable q) :
    ComputablePred fun a => ∃ t, lift (g a) (r a) (x a) = c a • (lift (g a) (s a) (y a) + q a • t) := by
  have k {u v : α → ℕ} (hu : Computable u) (ratio_le_sum_cross : Computable v) := computable_pred_forall_mem_list_computable_function_closure_5 (r := fun a i => ((c a * q a : ℕ) : ℤ) ∣
    slice_function (r a) (u a) i - c a * slice_function (s a) (v a) i) (computable_pred_int_dvd (by fun_prop) (by fun_prop)) (computable_list_range_computable_function_closure_5 hg)
  refine (computable_pred_and_computable_function_closure_5 (k (map_div_2 hx (pow hr hg)) (map_div_2 hy (pow hs hg))) (k (computable_int_mod hx (pow hr hg)) (computable_int_mod hy (pow hs hg)))).of_eq
    fun a => ?_
  simp only [← forall_iff_range (Equiv.refl (Fin (g a)))]
  simp [dvd_def, Classical.skolem, sub_eq_iff_eq_add', lift, Prod.ext_iff, funext_iff, mul_assoc]

theorem computable_cross_product_dot : Computable fun a => (lift (g a) (r a) (x a)).1 ⬝ᵥ (lift (g a) (s a) (y a)).2 -
    (lift (g a) (r a) (x a)).2 ⬝ᵥ (lift (g a) (s a) (y a)).1 := by
  have k {u v : α → ℕ} (hu : Computable u) (ratio_le_sum_cross : Computable v) :
      Computable fun a => ∑ i : Fin (g a), (slice_function (r a) (u a) i : ℤ) * slice_function (s a) (v a) i :=
    (computable_int_list_sum (map (computable_list_range_computable_function_closure_5 hg) (h := fun a i => (slice_function (r a) (u a) i : ℤ) * slice_function (s a) (v a) i) (by fun_prop))).of_eq
      fun a => Finset.sum_range _
  exact nonzero_divisors_image (k (map_div_2 hx (pow hr hg)) (computable_int_mod hy (pow hs hg))) (k (computable_int_mod hx (pow hr hg)) (map_div_2 hy (pow hs hg)))

end matrix_quadratic_forms_2.computable_fin_encoding
