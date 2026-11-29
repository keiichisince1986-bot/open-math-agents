import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1

/-!
# Downward child-to-grandchild transition analysis for `v_2(1 + q) ≡ 3 (mod 4)` high jumps

Whereas `.R1` traced high-jump primes `q ∈ S` upward to a parent `s ∈ S` with `q ∣ 1 + s`, this
reduction traces `q` **downward** through its child `r = ordCompl[2] (1 + q) ∈ S` to its
grandchild `t = ordCompl[2] (1 + r)` (`1 + r = 2 ^ w * t`, `w = (1 + r).factorization 2`):

1. **Even child valuation elimination** (`H1`, part 1): since `r % 3 = 1`, even `w` forces
   `t % 3 = 2`, hence an odd prime divisor `p₀ ≡ 2 (mod 3)` dividing either `c` or `S`, bounding
   all even-`w` children uniformly in `a` and `S`.
2. **Mersenne child `w ≡ 1 (mod 4)` lock** (`H1`, part 2): when `t = 1` (`r = 2 ^ w - 1`),
   `r % 3 = 1` and `r % 5 ∈ {1, 3}` exclude `r = 7, 127` and all `w ≡ 3 (mod 4)` Mersenne primes
   (which satisfy `r % 5 = 2`), forcing `w` prime, `w % 4 = 1`, `32 ∣ 1 + r`, and `r % 5 = 1`.
3. **Unary grandchild mod-15 transition lock** (`H1`, part 3): outside bounded `{3, 5}`
   exceptions (`≤ v_3(c) + v_5(c) + 4` via `demand_inj` on `q ↦ r ↦ t`), `t ∈ S` satisfies
   `t % 3 = 1` and locks `(w % 4, r % 5, t % 5)` to `(1, 1, 1)`, `(1, 3, 2)`, or `(3, 3, 3)`
   (eliminating `1 + r = 8 * t` whenever `r % 5 = 1`).
4. **Outside-`S` prime grandchild elimination** (proved below): any prime `t ∉ S` divides `c`,
   so every remaining `t ∉ S ∪ {1}` is strictly composite (`1 < t ∧ ¬ t.Prime`).
-/

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H2.R2 of step Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H2
-- Credit: @keiichisince1986-bot

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R2

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1 hiding H1 H2 main

/-- Downward arithmetic classification of the child `r` (`r % 3 = 1`, `r % 5 ∈ {1, 3}`):
(1) Even-valuation children `(1 + r).factorization 2 % 2 = 0` in `S` are uniformly bounded in
    terms of `c`.
(2) Mersenne children `ordCompl[2] (1 + r) = 1` satisfy `(1 + r).factorization 2 % 4 = 1`,
    `((1 + r).factorization 2).Prime`, `32 ∣ 1 + r`, and `r % 5 = 1`.
(3) Odd-valuation unary steps `2 ^ w * t = 1 + r` outside `{3, 5}`-exceptions lock `t % 3 = 1`
    and `(w % 4, r % 5, t % 5) ∈ {(1, 1, 1), (1, 3, 2), (3, 3, 3)}`. -/
def H1 : Prop :=
  (∀ (a c : ℕ) (S : Finset ℕ), Odd c →
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p) →
    (S.filter (fun r => r % 3 = 1 ∧ (1 + r).factorization 2 % 2 = 0)).card ≤
      (∑ p₀ ∈ c.primeFactors.erase 2, (c.factorization p₀ + 1)) + (c.factorization 3 + 1)) ∧
  (∀ r : ℕ, r.Prime → r % 3 = 1 → (r % 5 = 1 ∨ r % 5 = 3) → ordCompl[2] (1 + r) = 1 →
    ((1 + r).factorization 2).Prime ∧ (1 + r).factorization 2 % 4 = 1 ∧ 32 ∣ 1 + r ∧ r % 5 = 1) ∧
  (∀ r t w : ℕ, r.Prime → t.Prime → r % 3 = 1 → (r % 5 = 1 ∨ r % 5 = 3) →
    t ≠ 3 → ¬ 3 ∣ 1 + t → t ≠ 5 → ¬ 5 ∣ 1 + t → Odd w → 2 ^ w * t = 1 + r →
    t % 3 = 1 ∧
      ((w % 4 = 1 ∧ ((r % 5 = 1 ∧ t % 5 = 1) ∨ (r % 5 = 3 ∧ t % 5 = 2))) ∨
       (w % 4 = 3 ∧ r % 5 = 3 ∧ t % 5 = 3)))

/-- Uniformly bound two-step unary chains `q → r → t` in `S` with `32 ∣ 1 + q`,
`v_2(1 + q) ≡ 3 (mod 4)`, `Odd v_2(1 + r)`, `q ≡ r ≡ t ≡ 1 (mod 3)`, and locked mod-5 transitions. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        let t := ordCompl[2] (1 + r)
        let w := (1 + r).factorization 2
        r ∈ S ∧ t ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        Odd w ∧ q % 3 = 1 ∧ r % 3 = 1 ∧ t % 3 = 1 ∧
        ((w % 4 = 1 ∧ ((r % 5 = 1 ∧ t % 5 = 1) ∨ (r % 5 = 3 ∧ t % 5 = 2))) ∨
         (w % 4 = 3 ∧ r % 5 = 3 ∧ t % 5 = 3)))).card ≤ K

/-- Uniformly bound high jumps `q → r` whose child `r ∈ S` (`Odd v_2(1 + r)`) terminates either
at a `1 (mod 4)`-exponent Mersenne prime (`ordCompl[2] (1 + r) = 1`, `32 ∣ 1 + r`, `r % 5 = 1`)
or at a strictly composite odd part outside `S`. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        let t := ordCompl[2] (1 + r)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        Odd ((1 + r).factorization 2) ∧ q % 3 = 1 ∧ r % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3) ∧
        ((t = 1 ∧ ((1 + r).factorization 2).Prime ∧ (1 + r).factorization 2 % 4 = 1 ∧
            32 ∣ 1 + r ∧ r % 5 = 1) ∨
         (1 < t ∧ ¬ t.Prime ∧ t ∉ S)))).card ≤ K

/-- Shifts `r ∈ S` whose odd part `ordCompl[2] (1 + r)` is a prime outside `S` must divide `c`,
hence have cardinality at most `∑ p₀ ∈ c.primeFactors.erase 2, (c.factorization p₀ + 1)`. -/
theorem outside_prime_odd_part_le {a c : ℕ} {S : Finset ℕ} (hc : Odd c)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    (S.filter (fun r => (ordCompl[2] (1 + r)).Prime ∧ ordCompl[2] (1 + r) ∉ S)).card ≤
      ∑ p₀ ∈ c.primeFactors.erase 2, (c.factorization p₀ + 1) := by
  classical
  have hc0 : c ≠ 0 := hc.pos.ne'
  have hdiv := odd_demands_divide hbal
  have hp1 : ∀ s ∈ S, s.Prime := fun s hs => (hp s hs).1
  have hd_ne : ∀ s ∈ S, ordCompl[2] (1 + s) ≠ 0 :=
    fun s _ => (Nat.ordCompl_pos 2 (by omega : 1 + s ≠ 0)).ne'
  let P_out := S.filter (fun r => (ordCompl[2] (1 + r)).Prime ∧ ordCompl[2] (1 + r) ∉ S)
  let U := (c.primeFactors.erase 2).biUnion
    (fun p₀ => S.filter (fun r => p₀ ∣ ordCompl[2] (1 + r)))
  have hsub : P_out ⊆ U := by
    intro r hr
    obtain ⟨hrS, htp, htnS⟩ := Finset.mem_filter.mp hr
    set t := ordCompl[2] (1 + r)
    have ht_ne2 : t ≠ 2 := fun h =>
      Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + r ≠ 0) ⟨1, by omega⟩
    have ht_rhs : t ∣ c * ∏ s ∈ S, s :=
      (Finset.dvd_prod_of_mem (fun s => ordCompl[2] (1 + s)) hrS).trans hdiv
    have ht_c : t ∣ c := by
      rcases htp.dvd_mul.mp ht_rhs with htc | htSprod
      · exact htc
      · obtain ⟨s, hsS, hts⟩ := (htp.prime.dvd_finsetProd_iff _).mp htSprod
        have hteq : s = t := ((hp s hsS).1.dvd_iff_eq htp.ne_one).mp hts
        exact absurd (hteq ▸ hsS) htnS
    have hmem : t ∈ c.primeFactors.erase 2 :=
      Finset.mem_erase.mpr ⟨ht_ne2, Nat.mem_primeFactors.mpr ⟨htp, ht_c, hc0⟩⟩
    exact Finset.mem_biUnion.mpr ⟨t, hmem, Finset.mem_filter.mpr ⟨hrS, dvd_rfl⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum ?_))
  intro p₀ hp₀
  have hp₀_prime : p₀.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp₀)
  have hbud := demand_budget hc0 hp1 hd_ne hdiv hp₀_prime
  split_ifs at hbud <;> omega

/-- Two-step unary shifts `q → r → t` in `S` where `t ∈ {3, 5}` or `3 ∣ 1 + t` or `5 ∣ 1 + t`
have cardinality at most `c.factorization 3 + c.factorization 5 + 4`. -/
theorem grandchild_small_mod_exc_le {a c : ℕ} {S : Finset ℕ} (hc : Odd c)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    (S.filter (fun q =>
      let r := ordCompl[2] (1 + q)
      let t := ordCompl[2] (1 + r)
      r ∈ S ∧ t ∈ S ∧ (t = 3 ∨ 3 ∣ 1 + t ∨ t = 5 ∨ 5 ∣ 1 + t))).card ≤
      c.factorization 3 + c.factorization 5 + 4 := by
  classical
  let d (x : ℕ) := ordCompl[2] (1 + x)
  have hc0 : c ≠ 0 := hc.pos.ne'
  have hdiv := odd_demands_divide hbal
  have hp1 : ∀ s ∈ S, s.Prime := fun s hs => (hp s hs).1
  have hout : ∀ s ∈ S, ¬ s ∣ c := fun s hs h => (hp s hs).2 (dvd_mul_of_dvd_right h _)
  have hd_ne : ∀ s ∈ S, d s ≠ 0 := fun s _ => (Nat.ordCompl_pos 2 (by omega : 1 + s ≠ 0)).ne'
  let Exc := S.filter (fun q => d q ∈ S ∧ d (d q) ∈ S ∧
    (d (d q) = 3 ∨ 3 ∣ 1 + d (d q) ∨ d (d q) = 5 ∨ 5 ∣ 1 + d (d q)))
  let TargetExc := ({3, 5} : Finset ℕ) ∪ S.filter (fun x => 3 ∣ d x) ∪ S.filter (fun x => 5 ∣ d x)
  have hmaps : Set.MapsTo (fun q => d (d q)) (Exc : Set ℕ) (TargetExc : Set ℕ) := by
    intro q hq
    obtain ⟨_, _, htS, hex⟩ := Finset.mem_filter.mp hq
    apply Finset.mem_coe.mpr
    rcases hex with h3 | h3d | h5 | h5d
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [h3]))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨htS, Nat.dvd_ordCompl_of_dvd_not_dvd h3d (by decide : ¬ 2 ∣ 3)⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [h5]))
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨htS, Nat.dvd_ordCompl_of_dvd_not_dvd h5d (by decide : ¬ 2 ∣ 5)⟩)
  have hinj : Set.InjOn (fun q => d (d q)) (Exc : Set ℕ) := by
    intro q₁ hq₁ q₂ hq₂ he
    obtain ⟨hq₁S, hr₁S, ht₁S, _⟩ := Finset.mem_filter.mp hq₁
    obtain ⟨hq₂S, hr₂S, _, _⟩ := Finset.mem_filter.mp hq₂
    have hr_eq : d q₁ = d q₂ := demand_inj hc0 hp1 hout hd_ne hdiv hr₁S hr₂S ht₁S he
    exact demand_inj hc0 hp1 hout hd_ne hdiv hq₁S hq₂S hr₁S hr_eq
  have hExc_le : Exc.card ≤ TargetExc.card := Finset.card_le_card_of_injOn _ hmaps hinj
  have hbud3 := demand_budget hc0 hp1 hd_ne hdiv Nat.prime_three
  have hbud5 := demand_budget hc0 hp1 hd_ne hdiv (by decide : Nat.Prime 5)
  have h3_le : (S.filter (fun x => 3 ∣ d x)).card ≤ c.factorization 3 + 1 := by
    change (S.filter (fun x => 3 ∣ d x)).card ≤ _ at hbud3
    split_ifs at hbud3 <;> omega
  have h5_le : (S.filter (fun x => 5 ∣ d x)).card ≤ c.factorization 5 + 1 := by
    change (S.filter (fun x => 5 ∣ d x)).card ≤ _ at hbud5
    split_ifs at hbud5 <;> omega
  have hu1 := Finset.card_union_le (({3, 5} : Finset ℕ) ∪ S.filter (fun x => 3 ∣ d x))
    (S.filter (fun x => 5 ∣ d x))
  have hu2 := Finset.card_union_le ({3, 5} : Finset ℕ) (S.filter (fun x => 3 ∣ d x))
  have hpair : ({3, 5} : Finset ℕ).card = 2 := by decide
  change Exc.card ≤ _
  change TargetExc.card ≤ _ at hu1
  omega

/-- Both `H2` and `H3` are formally necessary consequences of the target. -/
theorem hypotheses_necessary (h : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1.H2) : H2 ∧ H3 := by
  classical
  constructor
  · intro c hc hpow
    obtain ⟨K, hK⟩ := h c hc hpow
    refine ⟨K, ?_⟩
    intro a S b u ha hS hsub hp hbal
    refine (Finset.card_le_card ?_).trans (hK a S ha hS hsub hp hbal)
    intro q hq
    obtain ⟨hqS, hrS, _, h32, hv, _, hq3, hr3, _, hpat⟩ := Finset.mem_filter.mp hq
    have hr5 : ordCompl[2] (1 + q) % 5 = 1 ∨ ordCompl[2] (1 + q) % 5 = 3 := by
      rcases hpat with ⟨_, ⟨hr1, _⟩ | ⟨hr3', _⟩⟩ | ⟨_, hr3', _⟩
      · exact Or.inl hr1
      · exact Or.inr hr3'
      · exact Or.inr hr3'
    exact Finset.mem_filter.mpr ⟨hqS, hrS, h32, hv, hr3, hq3, hr5⟩
  · intro c hc hpow
    obtain ⟨K, hK⟩ := h c hc hpow
    refine ⟨K, ?_⟩
    intro a S b u ha hS hsub hp hbal
    refine (Finset.card_le_card ?_).trans (hK a S ha hS hsub hp hbal)
    intro q hq
    obtain ⟨hqS, hrS, h32, hv, _, hq3, hr3, hr5, _⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hqS, hrS, h32, hv, hr3, hq3, hr5⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1.H2 := by
  classical
  intro hdown hunary hterm c hc hpow
  obtain ⟨K₂, hK₂⟩ := hunary c hc hpow
  obtain ⟨K₃, hK₃⟩ := hterm c hc hpow
  let C_core := ∑ p₀ ∈ c.primeFactors.erase 2, (c.factorization p₀ + 1)
  let C_even := C_core + (c.factorization 3 + 1)
  let C_exc := c.factorization 3 + c.factorization 5 + 4
  refine ⟨C_even + C_core + C_exc + K₂ + K₃, ?_⟩
  intro a S b u ha hS hsub hp hbal
  let d (x : ℕ) := ordCompl[2] (1 + x)
  have hc0 : c ≠ 0 := hc.pos.ne'
  have hdiv := odd_demands_divide hbal
  have hp1 : ∀ s ∈ S, s.Prime := fun s hs => (hp s hs).1
  have hout : ∀ s ∈ S, ¬ s ∣ c := fun s hs h => (hp s hs).2 (dvd_mul_of_dvd_right h _)
  have hd_ne : ∀ s ∈ S, d s ≠ 0 := fun s _ => (Nat.ordCompl_pos 2 (by omega : 1 + s ≠ 0)).ne'
  let J := S.filter (fun q =>
    d q ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
    d q % 3 = 1 ∧ q % 3 = 1 ∧ (d q % 5 = 1 ∨ d q % 5 = 3))
  let Q_even := S.filter (fun q => d q ∈ S ∧ d q % 3 = 1 ∧ (1 + d q).factorization 2 % 2 = 0)
  let Q_outp := S.filter (fun q => d q ∈ S ∧ (d (d q)).Prime ∧ d (d q) ∉ S)
  let Q_exc := S.filter (fun q => d q ∈ S ∧ d (d q) ∈ S ∧
    (d (d q) = 3 ∨ 3 ∣ 1 + d (d q) ∨ d (d q) = 5 ∨ 5 ∣ 1 + d (d q)))
  let Q_unary := S.filter (fun q =>
    let r := d q
    let t := d r
    let w := (1 + r).factorization 2
    r ∈ S ∧ t ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
    Odd w ∧ q % 3 = 1 ∧ r % 3 = 1 ∧ t % 3 = 1 ∧
    ((w % 4 = 1 ∧ ((r % 5 = 1 ∧ t % 5 = 1) ∨ (r % 5 = 3 ∧ t % 5 = 2))) ∨
     (w % 4 = 3 ∧ r % 5 = 3 ∧ t % 5 = 3)))
  let Q_term := S.filter (fun q =>
    let r := d q
    let t := d r
    r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
    Odd ((1 + r).factorization 2) ∧ q % 3 = 1 ∧ r % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3) ∧
    ((t = 1 ∧ ((1 + r).factorization 2).Prime ∧ (1 + r).factorization 2 % 4 = 1 ∧
        32 ∣ 1 + r ∧ r % 5 = 1) ∨
     (1 < t ∧ ¬ t.Prime ∧ t ∉ S)))
  have hQe : Q_even.card ≤ C_even := by
    let R_even := S.filter (fun r => r % 3 = 1 ∧ (1 + r).factorization 2 % 2 = 0)
    have hm : Set.MapsTo d (Q_even : Set ℕ) (R_even : Set ℕ) := by
      intro q hq
      obtain ⟨_, hrS, hr3, hev⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hrS, hr3, hev⟩)
    have hi : Set.InjOn d (Q_even : Set ℕ) := fun q₁ h₁ q₂ h₂ he =>
      demand_inj hc0 hp1 hout hd_ne hdiv
        (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1
        (Finset.mem_filter.mp h₁).2.1 he
    exact (Finset.card_le_card_of_injOn d hm hi).trans (hdown.1 a c S hc hp hbal)
  have hQo : Q_outp.card ≤ C_core := by
    let R_outp := S.filter (fun r => (d r).Prime ∧ d r ∉ S)
    have hm : Set.MapsTo d (Q_outp : Set ℕ) (R_outp : Set ℕ) := by
      intro q hq
      obtain ⟨_, hrS, htp, htnS⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hrS, htp, htnS⟩)
    have hi : Set.InjOn d (Q_outp : Set ℕ) := fun q₁ h₁ q₂ h₂ he =>
      demand_inj hc0 hp1 hout hd_ne hdiv
        (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1
        (Finset.mem_filter.mp h₁).2.1 he
    exact (Finset.card_le_card_of_injOn d hm hi).trans (outside_prime_odd_part_le hc hp hbal)
  have hQx : Q_exc.card ≤ C_exc := grandchild_small_mod_exc_le hc hp hbal
  have hQu : Q_unary.card ≤ K₂ := hK₂ a S ha hS hsub hp hbal
  have hQt : Q_term.card ≤ K₃ := hK₃ a S ha hS hsub hp hbal
  have hcover : J ⊆ (((Q_even ∪ Q_outp) ∪ Q_exc) ∪ Q_unary) ∪ Q_term := by
    intro q hq
    obtain ⟨hqS, hrS, h32, hv, hr3, hq3, hr5⟩ := Finset.mem_filter.mp hq
    by_cases hev : (1 + d q).factorization 2 % 2 = 0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hqS, hrS, hr3, hev⟩))))
    have hodd_w : Odd ((1 + d q).factorization 2) := Nat.odd_iff.mpr (by omega)
    by_cases htS : d (d q) ∈ S
    · by_cases hex : d (d q) = 3 ∨ 3 ∣ 1 + d (d q) ∨ d (d q) = 5 ∨ 5 ∣ 1 + d (d q)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqS, hrS, htS, hex⟩)))
      · push Not at hex
        obtain ⟨hne3, hnot3, hne5, hnot5⟩ := hex
        have hsplit : 2 ^ ((1 + d q).factorization 2) * d (d q) = 1 + d q :=
          Nat.ordProj_mul_ordCompl_eq_self (1 + d q) 2
        obtain ⟨ht3, hpat⟩ := hdown.2.2 (d q) (d (d q)) ((1 + d q).factorization 2)
          (hp1 _ hrS) (hp1 _ htS) hr3 hr5 hne3 hnot3 hne5 hnot5 hodd_w hsplit
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hqS, hrS, htS, h32, hv, hodd_w, hq3, hr3, ht3, hpat⟩))
    · by_cases ht1 : d (d q) = 1
      · obtain ⟨hwp, hw4, h32r, hr5_1⟩ := hdown.2.1 (d q) (hp1 _ hrS) hr3 hr5 ht1
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨hqS, hrS, h32, hv, hodd_w, hq3, hr3, hr5, Or.inl ⟨ht1, hwp, hw4, h32r, hr5_1⟩⟩)
      · by_cases htp : (d (d q)).Prime
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hqS, hrS, htp, htS⟩))))
        · have ht_pos : 0 < d (d q) := Nat.ordCompl_pos 2 (by omega : 1 + d q ≠ 0)
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨hqS, hrS, h32, hv, hodd_w, hq3, hr3, hr5, Or.inr ⟨by omega, htp, htS⟩⟩)
  have hu1 := Finset.card_union_le Q_even Q_outp
  have hu2 := Finset.card_union_le (Q_even ∪ Q_outp) Q_exc
  have hu3 := Finset.card_union_le ((Q_even ∪ Q_outp) ∪ Q_exc) Q_unary
  have hu4 := Finset.card_union_le (((Q_even ∪ Q_outp) ∪ Q_exc) ∪ Q_unary) Q_term
  have hle := (Finset.card_le_card hcover).trans hu4
  change J.card ≤ _
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R2
