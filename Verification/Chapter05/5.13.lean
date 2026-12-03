import Thesis

/-! Lemma 5.13 · proved

Manuscript proof: 06_primes.tex, lines 382–393

With the cited classical Romanov lemma as input, the divisor identity, the order comparison and the convergent Euler product for b(m)/m give summability of the stated series over all odd square-free integers.
-/

#check Thesis.Primes.Romanov.convergence
#print axioms Thesis.Primes.Romanov.convergence
#check Thesis.Primes.Romanov.comparison
#print axioms Thesis.Primes.Romanov.comparison
#check Thesis.Primes.Romanov.summable_factors
#print axioms Thesis.Primes.Romanov.summable_factors
#check Thesis.Primes.Romanov.classicalTerm
#print axioms Thesis.Primes.Romanov.classicalTerm
#check Thesis.Primes.Romanov.alpha_divisor_sum
#print axioms Thesis.Primes.Romanov.alpha_divisor_sum
#check Thesis.Primes.Romanov.order_dvd
#print axioms Thesis.Primes.Romanov.order_dvd
#check Thesis.Primes.Romanov.euler_product_nat
#print axioms Thesis.Primes.Romanov.euler_product_nat
#check Thesis.Primes.Romanov.local_summable
#print axioms Thesis.Primes.Romanov.local_summable
