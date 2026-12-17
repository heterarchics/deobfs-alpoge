import Proofs.rational_function_pair_decomp

noncomputable section

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel.rational_function_pair_decomposition

open MvPolynomial V.extended_scheme_height_properties V.algebraic_independence_bounding

theorem primrec_sum_map {α β : Type} [Primcodable α] [Primcodable β] {f : α → List β} {g : α → β → ℕ}
    (hf : Primrec f) (hg : Primrec₂ g) : Primrec fun a => ((f a).map (g a)).sum := by
  have hh : Primrec₂ fun (a : α) (p : β × ℕ) => g a p.1 + p.2 :=
    Primrec.nat_add.comp (hg.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  have h := Primrec.list_foldr hf (Primrec.const 0) hh
  refine h.of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons b l ih => simp [ih]

theorem primrec_size : Primrec size :=
  primrec_sum_map Primrec.id
    (Primrec.succ.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)))

def complex_bound_fn (a : List ℕ × certificate_type) : ℕ :=
  a.2.2.1.length + a.2.2.2.2.1 + a.1.length + 1 + size a.2.1 + (a.2.2.2.1.map size).sum +
    (a.2.2.2.2.2.1.map fun u => size u.1 + size u.2).sum + a.1.length * a.2.2.2.2.1

theorem primrec_complex_bound_fn : Primrec complex_bound_fn := by
  have c1 : Primrec fun a : List ℕ × certificate_type => a.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have c2 : Primrec fun a : List ℕ × certificate_type => a.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have box_theta_transform : Primrec fun a : List ℕ × certificate_type => a.2.2.2.1 := Primrec.fst.comp c2
  have cm : Primrec fun a : List ℕ × certificate_type => a.2.2.2.2.1 := Primrec.fst.comp (Primrec.snd.comp c2)
  have cf : Primrec fun a : List ℕ × certificate_type => a.2.2.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp c2))
  have c_k_in_T : Primrec fun a : List ℕ × certificate_type => a.1.length := Primrec.list_length.comp Primrec.fst
  have hQ : Primrec fun a : List ℕ × certificate_type => (a.2.2.2.1.map size).sum :=
    primrec_sum_map box_theta_transform (primrec_size.comp Primrec.snd)
  have hF : Primrec fun a : List ℕ × certificate_type => (a.2.2.2.2.2.1.map fun u => size u.1 + size u.2).sum :=
    primrec_sum_map cf (Primrec.nat_add.comp (primrec_size.comp (Primrec.fst.comp Primrec.snd))
      (primrec_size.comp (Primrec.snd.comp Primrec.snd)))
  have hD : Primrec fun a : List ℕ × certificate_type => size a.2.1 := primrec_size.comp (Primrec.fst.comp Primrec.snd)
  unfold complex_bound_fn
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.list_length.comp c1) cm) c_k_in_T)
      (Primrec.const 1)) hD) hQ) hF) (Primrec.nat_mul.comp c_k_in_T cm)

theorem getD_le_sum_map {α : Type} (l : List α) (d : α) (f : α → ℕ) (hd : f d = 0) (j : ℕ) :
    f (l.getD j d) ≤ (l.map f).sum := by
  by_cases h : j < l.length
  · rw [List.getD_eq_getElem _ _ h]
    exact List.le_sum_of_mem (List.mem_map.2 ⟨_, List.getElem_mem h, rfl⟩)
  · rw [List.getD_eq_default _ _ (not_lt.1 h), hd]
    exact Nat.zero_le _

section Bounds

variable (hB : polynomial_l1_norm_height) {σ : Type}
include hB

theorem poly_degree_monotone_algebraic_independence_bounding {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : main_estimates_and_descent g P) : main_estimates_and_descent g' P :=
  (hB σ σ g g' P 0).1 h hP

theorem degree_bound_of_one_degree_valuation_growth_lemmas (g : ℕ) : main_estimates_and_descent g (1 : MvPolynomial σ ℤ) := by
  have := (hB σ σ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using this

theorem divisibility_product_add {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P) (hQ : main_estimates_and_descent g' Q) :
    main_estimates_and_descent (g + g') (P * Q) :=
  (hB σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem prod_powers {ι : Type} (s : Finset ι) (v : ι → σ) (m : ℕ) :
    main_estimates_and_descent (s.card * m) (∏ i ∈ s, (X (v i) : MvPolynomial σ ℤ) ^ m) := by
  have hX : ∀ i, main_estimates_and_descent m ((X (v i) : MvPolynomial σ ℤ) ^ m) := fun i => by
    simpa using (hB σ σ 1 1 (X (v i)) 0).2.2.2.2.2.2.2.1 ((hB σ σ 1 1 0 0).2.2.1 (v i)) m
  exact ((hB σ ι m m 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s _ fun i _ => hX i).2

end Bounds

end bounded_height_framework.computable_polynomial_axioms_and_schanuel.rational_function_pair_decomposition
