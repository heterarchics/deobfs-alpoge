module
public import Proofs.sparse_poly_ops
import Proofs.sublist_enumeration
import Proofs.poly_system_rename

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial poly_primrec_encoding

open Encodable in
private theorem decode_existence (hcomplete : existence_property_gaussian_theta_transformations) (x : ℕ × List sparse_poly_ops) :
    ∃ k : ℕ, config_valid_gaussian_theta_transformations x.1 x.2 ((decode k).getD default) = true := by
  obtain ⟨c, hc⟩ := hcomplete x.1 x.2
  exact ⟨encode c, by simpa [encodek] using hc⟩

open Encodable in
private def canonical_decode (hcomplete : existence_property_gaussian_theta_transformations) (x : ℕ × List sparse_poly_ops) : config_type_gaussian_theta_transformations :=
  (decode (Nat.find (decode_existence hcomplete x))).getD default

private theorem canonical_decode_correct (hcomplete : existence_property_gaussian_theta_transformations) (x : ℕ × List sparse_poly_ops) :
    config_valid_gaussian_theta_transformations x.1 x.2 (canonical_decode hcomplete x) = true :=
  Nat.find_spec (decode_existence hcomplete x)

open Encodable in
private theorem canonical_decode_computable (hcomplete : existence_property_gaussian_theta_transformations) (hcomp : computability_property) :
    Computable (canonical_decode hcomplete) := by
  have hpred : ComputablePred fun p : (ℕ × List sparse_poly_ops) × ℕ =>
      config_valid_gaussian_theta_transformations p.1.1 p.1.2 ((decode p.2).getD default) = true :=
    ComputablePred.computable_iff.2 ⟨_, hcomp.1.comp (Computable.pair
      (Computable.fst.comp Computable.fst) (Computable.pair (Computable.snd.comp Computable.fst)
        (Computable.option_getD (Computable.decode.comp Computable.snd)
          (Computable.const default)))), rfl⟩
  exact Computable.option_getD (Computable.decode.comp (Computable.find hpred
    (decode_existence hcomplete))) (Computable.const default)

private def nat_max_upto (f : ℕ → ℕ) (N : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => max acc (f i)) N

private theorem nat_max_upto_bound (f : ℕ → ℕ) : ∀ {N i : ℕ}, i < N → f i ≤ nat_max_upto f N
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | N + 1, i, h => by
    change f i ≤ max (nat_max_upto f N) (f N)
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · exact (nat_max_upto_bound f h).trans (le_max_left _ _)
    · exact le_max_right _ _

private theorem nat_max_upto_computable {f : ℕ → ℕ → ℕ} {N : ℕ → ℕ} (hf : Computable₂ f)
    (hN : Computable N) : Computable fun s => nat_max_upto (f s) (N s) :=
  Computable.nat_rec hN (Computable.const 0)
    ((Primrec.nat_max.to_comp.comp (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂)

private def get_state_entry (s i : ℕ) : ℕ × List sparse_poly_ops := (indexed_polynomial_list s).getD i default

private theorem get_state_entry_computable : Computable₂ get_state_entry :=
  ((Primrec.list_getD default).comp (indexed_polynomial_list_primrec.comp Primrec.fst)
    Primrec.snd).to_comp.to₂

private def max_term_length (hcomplete : existence_property_gaussian_theta_transformations) (s : ℕ) : ℕ :=
  nat_max_upto (fun i => (canonical_decode hcomplete (get_state_entry s i)).1.length) (indexed_polynomial_list s).length

private def max_evaluation_cost (hcomplete : existence_property_gaussian_theta_transformations) (s : ℕ) : ℕ :=
  nat_max_upto (fun i => config_bound (get_state_entry s i).1 (canonical_decode hcomplete (get_state_entry s i)))
    (indexed_polynomial_list s).length + s + 1

private theorem max_term_length_computable (hcomplete : existence_property_gaussian_theta_transformations)
    (hcomp : computability_property) :
    Computable (max_term_length hcomplete) := by
  have hf : Computable₂ fun s i => (canonical_decode hcomplete (get_state_entry s i)).1.length :=
    (Computable.list_length.comp (Computable.fst.comp ((canonical_decode_computable hcomplete hcomp).comp
      get_state_entry_computable))).to₂
  have hN : Computable fun s => (indexed_polynomial_list s).length :=
    Computable.list_length.comp indexed_polynomial_list_primrec.to_comp
  exact nat_max_upto_computable hf hN

private theorem max_evaluation_cost_computable (hcomplete : existence_property_gaussian_theta_transformations)
    (hcomp : computability_property) :
    Computable (max_evaluation_cost hcomplete) := by
  have hf : Computable₂ fun s i =>
      config_bound (get_state_entry s i).1 (canonical_decode hcomplete (get_state_entry s i)) :=
    (hcomp.2.comp (Computable.pair (Computable.fst.comp get_state_entry_computable)
      ((canonical_decode_computable hcomplete hcomp).comp get_state_entry_computable))).to₂
  have hN : Computable fun s => (indexed_polynomial_list s).length :=
    Computable.list_length.comp indexed_polynomial_list_primrec.to_comp
  have hmax := nat_max_upto_computable hf hN
  exact Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp hmax Computable.id)
    (Computable.const 1)

private theorem bounded_by_monotone {α : Type} [Fintype α] [DecidableEq α] {V : implicit_function_data_gaussian_theta_transformations α}
    {s t : ℕ} (h : V.bounded_size_condition s) (hst : s ≤ t) : V.bounded_size_condition t := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hst' : (s : ℤ) ≤ t := by exact_mod_cast hst
  exact ⟨h1.trans hst, fun i => ⟨(h2 i).1.trans hst, fun a => ((h2 i).2 a).trans hst'⟩,
    h3.trans hst, fun a => (h4 a).trans hst'⟩

private def renamed_poly_list {ι κ : Type} {n : ℕ} (eι : ι ≃ Fin n) {k : ℕ} (matrix_property : κ ≃ Fin k)
    (ρ : κ → MvPolynomial ι ℤ) : List sparse_poly_ops :=
  List.ofFn fun j => mv_poly_to_encoding (rename eι (ρ (matrix_property.symm j)))

private theorem renamed_poly_list_get {ι κ : Type} {n : ℕ} (eι : ι ≃ Fin n) {k : ℕ} (matrix_property : κ ≃ Fin k)
    (ρ : κ → MvPolynomial ι ℤ) (j : Fin (renamed_poly_list eι matrix_property ρ).length) :
    ((renamed_poly_list eι matrix_property ρ).get j).mv_to_poly_equiv n =
      rename eι (ρ (matrix_property.symm (Fin.cast (by simp [renamed_poly_list]) j))) := by
  have := List.get_ofFn (fun j => mv_poly_to_encoding (rename eι (ρ (matrix_property.symm j)))) j
  rw [show (renamed_poly_list eι matrix_property ρ).get j = _ from this, mv_poly_encoding_roundtrip]
  rfl

private theorem renamed_poly_in_state {ι κ : Type} [Fintype ι] [Fintype κ]
    (eι : ι ≃ Fin (Fintype.card ι)) (matrix_property : κ ≃ Fin (Fintype.card κ))
    (ρ : κ → MvPolynomial ι ℤ) {s : ℕ}
    (hρ : bounded_integer_polynomial_family ρ s) : (Fintype.card ι, renamed_poly_list eι matrix_property ρ) ∈ indexed_polynomial_list s := by
  obtain ⟨hι, hκ, total_coeff_degree⟩ := hρ
  refine poly_list_in_indexed_list hι (by simpa [renamed_poly_list] using hκ) ?_
  intro c hc
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hc
  refine bounded_poly_encoding_in_list _ fun d hd => ⟨fun i => ?_, ?_⟩
  · exact ((monomial_le_degreeOf i hd).trans (degreeOf_le_totalDegree _ _)).trans
      ((totalDegree_rename_le _ _).trans (total_coeff_degree _).1)
  · exact coeff_bound_rename_subset eι.injective (total_coeff_degree _).2 d

private def pad_or_default {α : Type} {L : ℕ} (d : α) (f : Fin L → α) (m : ℕ) (t : Fin m) : α :=
  if h : (t : ℕ) < L then f ⟨t, h⟩ else d

private theorem pad_or_default_in_range {α : Type} {L : ℕ} (d : α) (f : Fin L → α) {m : ℕ} (t : Fin m)
    (h : (t : ℕ) < L) : pad_or_default d f m t = f ⟨t, h⟩ := by
  simp [pad_or_default, h]

private theorem pad_or_default_out_range {α : Type} {L : ℕ} (d : α) (f : Fin L → α) {m : ℕ}
    (t : Fin m)
    (h : ¬(t : ℕ) < L) : pad_or_default d f m t = d := by
  simp [pad_or_default, h]

private theorem fin_append_default_cast_eq {α : Type} {L : ℕ} (d : α) (f : Fin L → α) {m : ℕ} (h_support_finite_3 : L ≤ m)
    (t : Fin L) : pad_or_default d f m (Fin.castLE h_support_finite_3 t) = f t := by
  simp [pad_or_default]

public theorem effective_nullstellensatz_implication_gaussian_theta_transformations_2 :
    final_implication_gaussian_theta_transformations := by
  intro h_intro_74 hcomplete hcomp
  refine ⟨max_term_length hcomplete, max_evaluation_cost hcomplete, max_term_length_computable hcomplete hcomp,
    max_evaluation_cost_computable hcomplete hcomp, ?_⟩
  intro ι κ _ _ _ ρ s hρ
  set n := Fintype.card ι
  let eι : ι ≃ Fin n := Fintype.equivFin ι
  let matrix_property : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  have hmem : (n, renamed_poly_list eι matrix_property ρ) ∈ indexed_polynomial_list s := renamed_poly_in_state eι matrix_property ρ hρ
  obtain ⟨i, hi, exists_index_x⟩ :
      ∃ i < (indexed_polynomial_list s).length, get_state_entry s i = (n, renamed_poly_list eι matrix_property ρ) := by
    obtain ⟨i, hi, h⟩ := List.mem_iff_getElem.1 hmem
    exact ⟨i, hi, by rw [get_state_entry, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some, h]⟩
  set c := canonical_decode hcomplete (n, renamed_poly_list eι matrix_property ρ) with hc
  have config_valid_gaussian : config_valid_gaussian_theta_transformations n (renamed_poly_list eι matrix_property ρ) c = true :=
    canonical_decode_correct hcomplete (n, renamed_poly_list eι matrix_property ρ)
  have hlen : c.1.length ≤ max_term_length hcomplete s := by
    have := nat_max_upto_bound (fun i => (canonical_decode hcomplete (get_state_entry s i)).1.length) hi
    simpa [max_term_length, exists_index_x] using this
  have hsize : config_bound n c ≤ max_evaluation_cost hcomplete s := by
    have := nat_max_upto_bound
      (fun i => config_bound (get_state_entry s i).1 (canonical_decode hcomplete (get_state_entry s i))) hi
    simp only [exists_index_x] at this
    rw [← hc] at this
    unfold max_evaluation_cost
    omega
  have hcard : Fintype.card (Option ι) + 1 ≤ max_evaluation_cost hcomplete s + 1 := by
    have := hρ.1
    simp only [Fintype.card_option]
    unfold max_evaluation_cost
    omega
  obtain ⟨V, lam, hV, h_ideal_vanishes, hcover⟩ := h_intro_74 n (renamed_poly_list eι matrix_property ρ) c config_valid_gaussian
  let E : Fin (n + 1) ≃ Option ι := finSuccEquivLast.trans (Equiv.optionCongr eι.symm)
  have e_castsucc_eq : ∀ l : Fin n, E (Fin.castSucc l) = some (eι.symm l) := fun l => by
    change Equiv.optionCongr eι.symm (finSuccEquivLast (Fin.castSucc l)) = _
    rw [finSuccEquivLast_castSucc]
    rfl
  have h_last_is_none : E (Fin.last n) = none := by
    change Equiv.optionCongr eι.symm (finSuccEquivLast (Fin.last n)) = _
    rw [finSuccEquivLast_last]
    rfl
  have negation_vector_bound_3 : ((config_bound n c : ℕ) : ℤ) ≤ max_evaluation_cost hcomplete s := by exact_mod_cast hsize
  refine ⟨pad_or_default (implicit_function_data_gaussian_theta_transformations.option_measure_instance ι) (fun t => (V t).system_renamed_by_equiv E) _,
    pad_or_default 0 (fun t l => lam t (eι l)) _, ?_, ?_, ?_⟩
  · intro t
    by_cases h : (t : ℕ) < c.1.length
    · rw [pad_or_default_in_range _ _ _ h, pad_or_default_in_range _ _ _ h]
      obtain ⟨h1, h2, h3⟩ := hV ⟨t, h⟩
      exact ⟨(V _).property_preserved_under_rename_elimination_data_jacobi_presentation E h1,
        bounded_by_monotone ((V _).measure_preserved_under_equiv E h2) hsize, fun l => (h3 _).trans negation_vector_bound_3⟩
    · rw [pad_or_default_out_range _ _ _ h, pad_or_default_out_range _ _ _ h]
      refine ⟨implicit_function_data_gaussian_theta_transformations.option_measure_satisfies_property ι,
        implicit_function_data_gaussian_theta_transformations.option_measure_large_s ι ?_, fun l => by simp⟩
      simpa using hcard
  · intro t j
    by_cases h : (t : ℕ) < c.1.length
    · rw [pad_or_default_in_range _ _ _ h]
      have hj := h_ideal_vanishes ⟨t, h⟩ (Fin.cast (by simp [renamed_poly_list]) (matrix_property j))
      have h_aeval_eq_15 := (V ⟨t, h⟩).ideal_span_preserved_under_rename E hj
      have coefficients_realizable_as_mvpolynomials : rename E ((V ⟨t, h⟩).Δ * rename Fin.castSucc
          (((renamed_poly_list eι matrix_property ρ).get (Fin.cast (by simp [renamed_poly_list]) (matrix_property j))).mv_to_poly_equiv n)) =
          ((V ⟨t, h⟩).system_renamed_by_equiv E).Δ * rename some (ρ j) := by
        rw [renamed_poly_list_get, map_mul]
        congr 1
        rw [rename_rename, rename_rename]
        simp only [Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
        have h_sum_elim_eq : (⇑E ∘ Fin.castSucc) ∘ ⇑eι = some := by
          funext l
          simp [e_castsucc_eq, eι]
        rw [h_sum_elim_eq]
      rwa [coefficients_realizable_as_mvpolynomials] at h_aeval_eq_15
    · rw [pad_or_default_out_range _ _ _ h]
      simp [implicit_function_data_gaussian_theta_transformations.option_measure_instance]
  · intro K _ _ x hx
    have hx' : ∀ j : Fin (renamed_poly_list eι matrix_property ρ).length,
        aeval (x ∘ eι.symm) (((renamed_poly_list eι matrix_property ρ).get j).mv_to_poly_equiv n) = 0 := by
      intro j
      rw [renamed_poly_list_get, aeval_rename]
      have : (x ∘ eι.symm) ∘ eι = x := by funext l; simp
      rw [this]
      exact hx _
    obtain ⟨t₀, h1, h2⟩ := hcover K (x ∘ eι.symm) hx'
    have existence_special_eigenvector : (fun o : Option ι => o.elim (∑ l, ((lam t₀ (eι l) : ℤ) : K) * x l) x) ∘ E =
        Fin.lastCases (∑ l, (lam t₀ l : K) * (x ∘ eι.symm) l) (x ∘ eι.symm) := by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Function.comp_apply, h_last_is_none, Option.elim_none, Fin.lastCases_last]
        rw [← Equiv.sum_comp eι.symm]
        simp
      · simp [e_castsucc_eq]
    refine ⟨Fin.castLE hlen t₀, ?_, ?_⟩
    · rw [fin_append_default_cast_eq _ _ hlen, fin_append_default_cast_eq _ _ hlen]
      rintro ⟨_, hi⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hi
      have := (V t₀).renamed_eqn_compatibility E ⟨y, hy⟩
      simp only [Equiv.coe_toEmbedding] at this ⊢
      rw [this, aeval_rename, existence_special_eigenvector]
      exact h1 _
    · rw [fin_append_default_cast_eq _ _ hlen, fin_append_default_cast_eq _ _ hlen]
      change aeval _ (rename E (V t₀).Δ) ≠ 0
      rw [aeval_rename, existence_special_eigenvector]
      exact h2

end bounded_height_framework_2.gaussian_theta_transformations
