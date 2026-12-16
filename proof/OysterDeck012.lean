import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck012OKc1728 : Span terminate 1728 1752:=spanProof terminate 1728 24 (by decide +kernel)
theorem OysterDeck012OKc1752 : Span terminate 1752 1776:=spanProof terminate 1752 24 (by decide +kernel)
theorem OysterDeck012OKc1776 : Span terminate 1776 1800:=spanProof terminate 1776 24 (by decide +kernel)
theorem OysterDeck012OKc1800 : Span terminate 1800 1824:=spanProof terminate 1800 24 (by decide +kernel)
theorem OysterDeck012OKc1824 : Span terminate 1824 1848:=spanProof terminate 1824 24 (by decide +kernel)
theorem OysterDeck012OKc1848 : Span terminate 1848 1872:=spanProof terminate 1848 24 (by decide +kernel)
theorem OysterDeck012OK : Span terminate 1728 1872:=(spanJoin (spanJoin OysterDeck012OKc1728 (spanJoin OysterDeck012OKc1752 OysterDeck012OKc1776)) (spanJoin OysterDeck012OKc1800 (spanJoin OysterDeck012OKc1824 OysterDeck012OKc1848)))
end K3.Oyster
